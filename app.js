const HISTORY_KEY = 'calculator-history-v1';
const THEME_KEY = 'color-scheme';
const MAX_HISTORY = 30;

const expressionDisplay = document.getElementById('expression-display');
const resultDisplay = document.getElementById('result-display');
const sciKeypad = document.getElementById('sci-keypad');
const modeToggle = document.getElementById('mode-toggle');
const angleToggle = document.getElementById('angle-toggle');
const historyToggle = document.getElementById('history-toggle');
const historyPanel = document.getElementById('history-panel');
const historyList = document.getElementById('history-list');
const historyEmpty = document.getElementById('history-empty');
const clearHistoryBtn = document.getElementById('clear-history');
const themeToggle = document.getElementById('theme-toggle');
const copyBtn = document.getElementById('copy-btn');
const copyLabel = document.getElementById('copy-label');

let expression = '';
let lastResult = '0';
let justEvaluated = false;
let isDegreeMode = true;
let history = loadHistory();

// ---------- Safe Expression Tokenizer & Recursive-Descent Parser ----------

const CONSTANTS = {
  π: Math.PI,
  e: Math.E,
};

const FUNCTIONS = new Set(['sin', 'cos', 'tan', 'log', 'ln', 'sqrt']);

function tokenize(input) {
  const tokens = [];
  let i = 0;

  while (i < input.length) {
    const ch = input[i];

    if (ch === ' ' || ch === '\t') {
      i++;
      continue;
    }

    if (/\d|\./.test(ch)) {
      let numStr = '';
      let dotCount = 0;
      while (i < input.length && /[\d.]/.test(input[i])) {
        if (input[i] === '.') dotCount++;
        if (dotCount > 1) throw new Error('Invalid number');
        numStr += input[i++];
      }
      if (numStr === '.') throw new Error('Invalid number');
      tokens.push({ type: 'number', value: Number(numStr) });
      continue;
    }

    if (ch === 'π') {
      tokens.push({ type: 'number', value: CONSTANTS.π });
      i++;
      continue;
    }

    if (/[a-zA-Z]/.test(ch)) {
      let ident = '';
      while (i < input.length && /[a-zA-Z]/.test(input[i])) {
        ident += input[i++];
      }
      if (ident === 'e') {
        tokens.push({ type: 'number', value: CONSTANTS.e });
      } else if (FUNCTIONS.has(ident)) {
        tokens.push({ type: 'func', value: ident });
      } else {
        throw new Error(`Unknown token: ${ident}`);
      }
      continue;
    }

    if ('+-*/^%()'.includes(ch)) {
      if (ch === '(') tokens.push({ type: 'lparen', value: ch });
      else if (ch === ')') tokens.push({ type: 'rparen', value: ch });
      else tokens.push({ type: 'op', value: ch });
      i++;
      continue;
    }

    throw new Error(`Unexpected character: ${ch}`);
  }

  return insertImplicitMultiplication(tokens);
}

function insertImplicitMultiplication(tokens) {
  const out = [];
  for (let i = 0; i < tokens.length; i++) {
    const curr = tokens[i];
    const prev = out[out.length - 1];

    if (prev) {
      const prevIsValue = prev.type === 'number' || prev.type === 'rparen';
      const currStartsGroup =
        curr.type === 'lparen' || curr.type === 'func' || curr.type === 'number';
      if (prevIsValue && currStartsGroup) {
        out.push({ type: 'op', value: '*' });
      }
    }
    out.push(curr);
  }
  return out;
}

function evaluateExpression(rawExpr, degMode) {
  if (!rawExpr.trim()) return 0;
  const tokens = tokenize(rawExpr);
  let pos = 0;

  const peek = () => tokens[pos];
  const consume = () => tokens[pos++];

  function parseExpression() {
    let left = parseTerm();
    while (peek()?.type === 'op' && (peek().value === '+' || peek().value === '-')) {
      const op = consume().value;
      const right = parseTerm();
      left = op === '+' ? left + right : left - right;
    }
    return left;
  }

  function parseTerm() {
    let left = parsePower();
    while (
      peek()?.type === 'op' &&
      (peek().value === '*' || peek().value === '/' || peek().value === '%')
    ) {
      const op = consume().value;
      const right = parsePower();
      if (op === '*') left *= right;
      else if (op === '/') {
        if (right === 0) throw new Error('Cannot divide by zero');
        left /= right;
      } else {
        if (right === 0) throw new Error('Cannot divide by zero');
        left %= right;
      }
    }
    return left;
  }

  function parsePower() {
    const base = parseUnary();
    if (peek()?.type === 'op' && peek().value === '^') {
      consume();
      const exponent = parsePower(); // right-associative
      return Math.pow(base, exponent);
    }
    return base;
  }

  function parseUnary() {
    if (peek()?.type === 'op' && (peek().value === '+' || peek().value === '-')) {
      const op = consume().value;
      const val = parseUnary();
      return op === '-' ? -val : val;
    }
    return parsePrimary();
  }

  function parsePrimary() {
    const token = peek();
    if (!token) throw new Error('Incomplete expression');

    if (token.type === 'number') {
      consume();
      return token.value;
    }

    if (token.type === 'func') {
      const fnName = consume().value;
      if (peek()?.type !== 'lparen') {
        throw new Error(`Expected '(' after ${fnName}`);
      }
      consume(); // '('
      const arg = parseExpression();
      if (peek()?.type !== 'rparen') {
        throw new Error('Missing closing parenthesis');
      }
      consume(); // ')'
      return applyFunction(fnName, arg, degMode);
    }

    if (token.type === 'lparen') {
      consume();
      const val = parseExpression();
      if (peek()?.type !== 'rparen') {
        throw new Error('Missing closing parenthesis');
      }
      consume();
      return val;
    }

    throw new Error('Invalid syntax');
  }

  const result = parseExpression();
  if (pos < tokens.length) {
    throw new Error('Unexpected trailing input');
  }
  if (!Number.isFinite(result)) {
    throw new Error('Math error');
  }
  return result;
}

function applyFunction(name, arg, degMode) {
  const toRad = (v) => (degMode ? (v * Math.PI) / 180 : v);
  switch (name) {
    case 'sin':
      return Math.sin(toRad(arg));
    case 'cos':
      return Math.cos(toRad(arg));
    case 'tan': {
      const rad = toRad(arg);
      if (Math.abs(Math.cos(rad)) < 1e-15) throw new Error('Undefined');
      return Math.tan(rad);
    }
    case 'log':
      if (arg <= 0) throw new Error('Domain error');
      return Math.log10(arg);
    case 'ln':
      if (arg <= 0) throw new Error('Domain error');
      return Math.log(arg);
    case 'sqrt':
      if (arg < 0) throw new Error('Domain error');
      return Math.sqrt(arg);
    default:
      throw new Error(`Unknown function: ${name}`);
  }
}

function formatNumber(num) {
  if (Object.is(num, -0) || Math.abs(num) < 1e-14) return '0';
  const cleaned = Number(num.toPrecision(12));
  if (Math.abs(cleaned) >= 1e12 || (Math.abs(cleaned) > 0 && Math.abs(cleaned) < 1e-9)) {
    return cleaned.toExponential(6).replace(/\.?0+e/, 'e');
  }
  return String(cleaned);
}

function formatDisplayExpression(expr) {
  return expr
    .replaceAll('*', '×')
    .replaceAll('/', '÷')
    .replaceAll('-', '−')
    .replaceAll('sqrt(', '√(');
}

// ---------- Calculator Actions ----------

function updateDisplay({ showLivePreview = true } = {}) {
  expressionDisplay.textContent = formatDisplayExpression(expression);
  expressionDisplay.scrollLeft = expressionDisplay.scrollWidth;
  resultDisplay.classList.remove('is-error');

  if (!expression) {
    resultDisplay.textContent = lastResult;
    return;
  }

  if (showLivePreview) {
    try {
      const val = evaluateExpression(expression, isDegreeMode);
      resultDisplay.textContent = formatNumber(val);
    } catch {
      // Keep previous display while user is mid-expression
    }
  }
}

function appendDigit(digit) {
  if (justEvaluated) {
    expression = '';
    justEvaluated = false;
  }
  expression += digit;
  updateDisplay();
}

function appendDecimal() {
  if (justEvaluated) {
    expression = '0';
    justEvaluated = false;
  }
  const match = expression.match(/([\d.]+)$/);
  if (match && match[1].includes('.')) return;
  if (!match) {
    expression += expression && /[\dπe)]$/.test(expression) ? '*0.' : '0.';
  } else {
    expression += '.';
  }
  updateDisplay();
}

function appendOperator(op) {
  if (justEvaluated) {
    expression = lastResult === 'Error' ? '' : lastResult;
    justEvaluated = false;
  }

  if (!expression) {
    if (op === '-') {
      expression = '-';
      updateDisplay({ showLivePreview: false });
    }
    return;
  }

  if (/[+\-*/^%]$/.test(expression)) {
    expression = expression.slice(0, -1) + op;
  } else if (!expression.endsWith('(')) {
    expression += op;
  }
  updateDisplay({ showLivePreview: false });
}

function appendFunction(fnCall) {
  if (justEvaluated) {
    expression = '';
    justEvaluated = false;
  }
  expression += fnCall;
  updateDisplay({ showLivePreview: false });
}

function appendConstant(sym) {
  if (justEvaluated) {
    expression = '';
    justEvaluated = false;
  }
  expression += sym;
  updateDisplay();
}

function appendPowerTwo() {
  if (justEvaluated) {
    expression = lastResult === 'Error' ? '' : lastResult;
    justEvaluated = false;
  }
  if (!expression || /[+\-*/^%(]$/.test(expression)) return;
  expression += '^2';
  updateDisplay();
}

function appendParenthesis() {
  if (justEvaluated) {
    expression = '';
    justEvaluated = false;
  }
  const openCount = (expression.match(/\(/g) || []).length;
  const closeCount = (expression.match(/\)/g) || []).length;
  const lastChar = expression.slice(-1);

  if (openCount > closeCount && /[\dπe)]/.test(lastChar)) {
    expression += ')';
  } else {
    expression += '(';
  }
  updateDisplay({ showLivePreview: false });
}

function applyPercent() {
  if (!expression && lastResult !== '0' && lastResult !== 'Error') {
    expression = lastResult;
  }
  if (!expression) return;
  try {
    const val = evaluateExpression(expression, isDegreeMode) / 100;
    const formatted = formatNumber(val);
    expression = formatted;
    lastResult = formatted;
    justEvaluated = true;
    updateDisplay();
  } catch {
    showError('Invalid expression');
  }
}

function backspace() {
  if (justEvaluated) {
    clearAll();
    return;
  }
  const fnMatch = expression.match(/(sin|cos|tan|log|ln|sqrt)\($/);
  if (fnMatch) {
    expression = expression.slice(0, -fnMatch[0].length);
  } else {
    expression = expression.slice(0, -1);
  }
  if (!expression) lastResult = '0';
  updateDisplay();
}

function clearAll() {
  expression = '';
  lastResult = '0';
  justEvaluated = false;
  resultDisplay.classList.remove('is-error');
  updateDisplay();
}

function evaluate() {
  if (!expression) return;
  try {
    const val = evaluateExpression(expression, isDegreeMode);
    const formatted = formatNumber(val);
    addHistoryItem(formatDisplayExpression(expression), formatted);
    lastResult = formatted;
    resultDisplay.classList.remove('is-error');
    resultDisplay.textContent = formatted;
    justEvaluated = true;
  } catch (err) {
    showError(err.message || 'Error');
  }
}

function showError(message) {
  resultDisplay.textContent = message;
  resultDisplay.classList.add('is-error');
  justEvaluated = true;
}

// ---------- History Management ----------

function loadHistory() {
  try {
    const raw = localStorage.getItem(HISTORY_KEY);
    const parsed = raw ? JSON.parse(raw) : [];
    return Array.isArray(parsed) ? parsed : [];
  } catch {
    return [];
  }
}

function saveHistory() {
  try {
    localStorage.setItem(HISTORY_KEY, JSON.stringify(history));
  } catch {
    // Ignore storage quota / privacy errors
  }
}

function addHistoryItem(expr, result) {
  history.unshift({ expr, result });
  if (history.length > MAX_HISTORY) {
    history.length = MAX_HISTORY;
  }
  saveHistory();
  renderHistory();
}

function renderHistory() {
  historyList.replaceChildren();
  historyEmpty.hidden = history.length > 0;

  for (const item of history) {
    const li = document.createElement('li');
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'history-item-btn';
    btn.setAttribute('aria-label', `${item.expr} equals ${item.result}. Click to reuse result.`);

    const exprSpan = document.createElement('span');
    exprSpan.className = 'history-expr';
    exprSpan.textContent = `${item.expr} =`;

    const resSpan = document.createElement('span');
    resSpan.className = 'history-res';
    resSpan.textContent = item.result;

    btn.append(exprSpan, resSpan);
    btn.addEventListener('click', () => {
      expression = item.result;
      lastResult = item.result;
      justEvaluated = false;
      updateDisplay();
    });

    li.append(btn);
    historyList.append(li);
  }
}

// ---------- Theme Toggle (System / Light / Dark) ----------

function getSystemScheme() {
  return window.matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light';
}

function getRenderedScheme() {
  const metaContent = document.querySelector('meta[name="color-scheme"]').content;
  if (metaContent === 'light' || metaContent === 'dark') return metaContent;
  return getSystemScheme();
}

function toggleTheme() {
  const target = getRenderedScheme() === 'dark' ? 'light' : 'dark';
  const system = getSystemScheme();
  const meta = document.querySelector('meta[name="color-scheme"]');

  if (target === system) {
    meta.content = 'light dark';
    try {
      localStorage.removeItem(THEME_KEY);
    } catch {
      // Ignore
    }
  } else {
    meta.content = target;
    try {
      localStorage.setItem(THEME_KEY, target);
    } catch {
      // Ignore
    }
  }
}

window.addEventListener('storage', (event) => {
  if (event.key === THEME_KEY) {
    const next = event.newValue === 'light' || event.newValue === 'dark' ? event.newValue : 'light dark';
    document.querySelector('meta[name="color-scheme"]').content = next;
  }
});

// ---------- Event Listeners ----------

document.querySelector('.calculator').addEventListener('click', (event) => {
  const btn = event.target.closest('button[data-action]');
  if (!btn) return;

  const { action, value } = btn.dataset;
  switch (action) {
    case 'digit':
      appendDigit(value);
      break;
    case 'decimal':
      appendDecimal();
      break;
    case 'op':
      appendOperator(value);
      break;
    case 'fn':
      appendFunction(value);
      break;
    case 'const':
      appendConstant(value);
      break;
    case 'power':
      appendPowerTwo();
      break;
    case 'paren':
      appendParenthesis();
      break;
    case 'percent':
      applyPercent();
      break;
    case 'backspace':
      backspace();
      break;
    case 'clear':
      clearAll();
      break;
    case 'equals':
      evaluate();
      break;
  }
});

modeToggle.addEventListener('click', () => {
  const next = modeToggle.getAttribute('aria-pressed') !== 'true';
  modeToggle.setAttribute('aria-pressed', String(next));
  sciKeypad.hidden = !next;
  angleToggle.hidden = !next;
});

angleToggle.addEventListener('click', () => {
  isDegreeMode = !isDegreeMode;
  angleToggle.textContent = isDegreeMode ? 'DEG' : 'RAD';
  angleToggle.setAttribute('aria-pressed', String(!isDegreeMode));
  updateDisplay();
});

historyToggle.addEventListener('click', () => {
  const next = historyToggle.getAttribute('aria-expanded') !== 'true';
  historyToggle.setAttribute('aria-expanded', String(next));
  historyPanel.hidden = !next;
});

clearHistoryBtn.addEventListener('click', () => {
  history = [];
  saveHistory();
  renderHistory();
});

themeToggle.addEventListener('click', toggleTheme);

copyBtn.addEventListener('click', async () => {
  const text = resultDisplay.textContent;
  if (!text) return;
  try {
    await navigator.clipboard.writeText(text);
    copyLabel.textContent = 'Copied!';
    setTimeout(() => {
      copyLabel.textContent = 'Copy';
    }, 1500);
  } catch {
    copyLabel.textContent = 'Failed';
    setTimeout(() => {
      copyLabel.textContent = 'Copy';
    }, 1500);
  }
});

// Keyboard support
document.addEventListener('keydown', (event) => {
  if (event.ctrlKey || event.metaKey || event.altKey) return;

  const { key } = event;
  if (/^\d$/.test(key)) {
    event.preventDefault();
    appendDigit(key);
  } else if (key === '.') {
    event.preventDefault();
    appendDecimal();
  } else if (['+', '-', '*', '/', '^'].includes(key)) {
    event.preventDefault();
    appendOperator(key);
  } else if (key === '%') {
    event.preventDefault();
    applyPercent();
  } else if (key === '(' || key === ')') {
    event.preventDefault();
    if (justEvaluated) {
      expression = '';
      justEvaluated = false;
    }
    expression += key;
    updateDisplay({ showLivePreview: false });
  } else if (key === 'Enter' || key === '=') {
    // Allow Enter to activate focused buttons naturally unless focus is on body/non-button
    if (document.activeElement?.tagName === 'BUTTON' && key === 'Enter') return;
    event.preventDefault();
    evaluate();
  } else if (key === 'Backspace') {
    event.preventDefault();
    backspace();
  } else if (key === 'Escape' || key === 'Delete') {
    event.preventDefault();
    clearAll();
  }
});

renderHistory();
updateDisplay();
