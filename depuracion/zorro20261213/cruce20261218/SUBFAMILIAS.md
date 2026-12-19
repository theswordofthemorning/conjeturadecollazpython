# Ratón y Leonas · Casillas completas de los 6800 padres

[Dos métodos](LECTURA.md) · [Ley del mínimo](LEY.md) · [Control entero](evidencia/uniformes.csv)

Sea \(M=589824=9\cdot2^{16}\). El padre \(r\) representa \(r+Mt\), \(t\ge0\). Al fijar \(n\) bits bajos de \(t\) se obtienen \(2^n\) casillas en el padre. En el universo completo son \(M2^n\) progresiones. Una casilla está resuelta cuando **cada** \(x>1\) de ella se reúne con algún \(0<y<x\), con índices libres que pueden depender de \(x\). Aquí \(T\) es el atajo y \(w_j\) cuenta los impares antes del paso \(j\). Se continúa después de 1. Se puede medir la reunión tanto en \(T\) como en el mapa clásico \(C\).

## Resultado con la premisa del laboratorio

Porcentaje inferior garantizado con [Plazos](lean/Plazos.lean). Cada fila utiliza el módulo nuevo de su segunda columna. Los decimales de la derecha se redondean hacia abajo.

| Último índice \(j\) de paridades | Módulo | Casillas conservadas por la criba | Resueltas sobre el total |
| ---: | ---: | ---: | ---: |
| 16 | \(M\) | 6800 | 98,8471137 % |
| 18 | \(4M\) | 23520 | 99,0030924 % |
| 51 | \(2^{35} M\) | 19655659093360 | 99,9030125 % |
| 95 | \(2^{79} M\) | 35240371628064870352431795 | 99,9901156 % |
| 146 | \(2^{130} M\) | véase el [entero](evidencia/uniformes.csv) | 99,9990440 % |
| 200 | \(2^{184} M\) | véase el [entero](evidencia/uniformes.csv) | 99,9999036 % |

En cada padre inicial por separado, [Uniformes](lean/Uniformes.lean) garantiza más del 99,9 % de sus casillas completas con 195 bits adicionales, y más del 99,9999 % con 373. El control calcula también la fila anterior a cada cruce. El índice \(j=16+n\) mide la información consumida por la criba. La reunión que da el certificado puede suceder después.

**Padres originales retirados por esta tabla, cero.** Una sola excepción seguiría dentro de una casilla conservada en cada nivel. Incluso en los niveles calculados sobrevive el prefijo de unos. Sumar porcentajes de filas distintas contaría varias veces los mismos orígenes.

## De dónde sale la criba

1. Sea \(m\) el menor entero positivo de su clase de reunión y \(m>1\). [Raices](lean/Raices.lean) da \(m\bmod M\) en los 6800 por el árbol previo. [BasesAltas](lean/BasesAltas.lean) reduce los 870400 orígenes \(r+Mt,\ 0\le t<128\) en instantes \(16+8k,\ 0\le k\le45\) de \(T\). Una tabla de 256 residuos da el efecto de ocho pasos con pendiente \(3^{w_8}/256\). El núcleo comprueba todas las filas y la interpretación de cada celda. [Desde128](lean/Desde128.lean) concluye \(m\ge75497472\) y llegada a 1 para **todos** los positivos menores, por existencia del mínimo de clase. [Control independiente](control/bases.py) y [fechas](evidencia/bases.csv).
2. Por minimalidad \(T^j m\ge m\). Para \(B=3\cdot2^{26}\), cada factor aditivo del paso impar se absorbe multiplicando su pendiente por \(1+1/B\), ya que \(1/(3T^i m)\le 1/B\). Se obtiene
   \[
    (2B)^j T^j m \le 3^{w_j}(B+1)^j m.
   \]
   Como \(3^{4961}(B+1)^{7863}<(2B)^{7863}\), en cada \(j>0\) se requiere \(w_j\ge c_j=\lfloor4961j/7863\rfloor+1\). Es una barrera por enteros para todo \(j\). La coincidencia con el primer exponente que cumple \(3^w>2^j\) se comprueba sólo en las fechas usadas en [letras.py](control/letras.py).
3. Para \(j>0\), \(z=T^j m\) tiene resto 1 o 2 módulo 3. [PrecioLateral](../victus3_20261218/lean/PrecioLateral.lean) asigna un signo \(s_j\). En resto 1 es la paridad del sitio. En resto 2 se hereda el signo siguiente hasta llegar a resto 1. Existe y es único. Si vale 0 el sitio se reúne con \(\lfloor z/3\rfloor>0\), que por minimalidad debe ser al menos \(m\). Se gana así \(3m\le z\). En los dos signos [PendienteFina](lean/PendienteFina.lean) da la exigencia común \(w_j+s_j-1\ge c_j\).
4. Al paso 16 se conocen \(w_{16}\) y el resto ternario de \(T^{16}m\). Al leer la paridad siguiente se suma al peso, y el nuevo resto es 2 si la entrada es impar, o \(3-a\) para entrada par de resto \(a\). Si el peso coincide con la barrera, se exige signo 1 en el sitio. Mientras el resto sea 2 se arrastra esta exigencia. Al ver resto 1 la paridad debe satisfacerla y se borra la memoria. Al acabar se conservan todas las exigencias indecisas. [Rastros](lean/Rastros.lean) mantiene el invariante en cada prolongación.
5. El coeficiente de \(t\) al paso 16 es \(9\cdot3^{w_{16}}\), impar. Tras consumir \(i\) bits la pareja de prolongaciones da una entrada par y una impar. Se cuentan las cuatro posibilidades de resto y memoria por peso. [Renglones](lean/Renglones.lean), [DosSeries](lean/DosSeries.lean) y [CuatroCuentas](lean/CuatroCuentas.lean) prueban el recuento por cuatro enteros en base \(2^{n+14}\). Incluso \(6800\cdot2^n\) es menor que esa base menos uno. Evaluar módulo base menos uno suma las cifras sin perder multiplicidades.
6. [Celdas](lean/Celdas.lean) y [CalculoLetras](lean/CalculoLetras.lean) añaden el candidato 1 una sola vez. [Subfamilias](lean/Subfamilias.lean) quita ese 1 al contar las casillas abiertas. Prueba periodicidad de la ficha módulo \(M2^n\), por lo que cualquier casilla descartada carece de mínimo global mayor que 1. Para todo miembro mayor que 1 hay entonces un socio menor. La prueba no depende de una frecuencia en las prolongaciones.

## Cota a escala arbitraria dentro de un padre

Sea \(U_r(n)\) el número de \(t<2^n\) para los que **existe** un \(l\ge0\) tal que \(r+M(t+2^n l)\) carece de socio menor. Para todos los 6800 y todo \(20k\le n\),

\[
   2^k U_r(n)\le 24\cdot 2^n .
\]

Se usa la barrera más sencilla \(149w_j>94j\) y se concede a todos los padres el peso inicial 16. Para esta recta se cobra el factor \(1+1/12288\) exclusivamente en los \(w_j\) pasos impares. Resultan \(2^j4096^{w_j}\le12289^{w_j}\) y \(12289^{94}<2^{149}4096^{94}\). Para \(\mu=94/55\), la suma de \(\mu^w\) sobre ramas que pasan los prefijos está acotada por \(\mu^{16}(1+\mu)^n\). Cada rama viva cuesta al menos \(\mu^{\lfloor94(16+n)/149\rfloor+1}\). El bloque de veinte gana un factor dos por
\[
  (2((1+\mu)/2)^{20})^{149}\le\mu^{1880},
  \qquad \mu^{880}\le24^{149}.
\]
Los bits restantes no aumentan el cociente normalizado. [Escala](lean/Escala.lean) y [Momento](lean/Momento.lean) dan también \(U_r(20k)\le24\cdot2^{19k}\). Vale para casillas con al menos una excepción verdadera aunque la barrera conserve casillas adicionales.

La cuenta por el peor peso se contrasta con [uniformes.py](control/uniformes.py). La comparación de la primera barrera, la nueva recta y el signo en los mismos parámetros está en [letras.csv](evidencia/letras.csv). Sus tres recuentos de candidatos incluyen el 1.
