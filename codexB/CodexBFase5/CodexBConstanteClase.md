# Una constante de la clase que se lee en sus V

[Inicio](README.md) · [Orden del árbol](CodexBOrdenV.md) · [Cómo se construyen ramas](CodexBPerdidasV.md) · [Qué vuelve](CodexBCapasV.md)

## Dos maneras de obtener el mismo número

Para \(y>0\) y una fecha i del atajo T, sea
\[
 D_i(y)=\frac{2^iT^i y}{3^{w_i(y)}y}.
\]
Se inicia en uno, se mantiene en cada paso par y se multiplica por
\(1+1/(3z)\) al pasar por un impar z. Este factor acumula el efecto de
los +1 en relación con la parte multiplicativa. Dos enteros pertenecen
a la misma clase si llegan a algún sitio común, con relojes libres.

**Primera lectura.** Dentro de la clase C de x se consideran los y
primos con tres. Desde cada y se conservan las fechas de récord físico,
incluida la fecha cero. Se define
\[
                  D(C)=\sup_{y,i}D_i(y).
\]
[ConstanteClase](lean/CodexBConstanteClase.lean) demuestra que
\(1<D(C)\le 2^{620}\) y que se obtiene el mismo valor desde cualquier
miembro de C. La cota superior usa un camino sin repeticiones.
En una clase con ciclo sería incorrecto dejar que la fórmula acumule
vueltas repetidas. El límite inferior estricto se obtiene buscando
un predecesor impar primo con tres.

**Segunda lectura.** En el árbol físico de P se miran solo las cimas
pares \(z\equiv2\bmod6\). Si z llega en i pasos, se anota
\(\rho_P(z)=2^i/3^{w_i(z)}\). Sea \(M(P)\) el máximo de esas cantidades,
o cero si no hay ninguna. A este fin P mismo cuenta si cumple el residuo.

**Demostrado en Lean.** Si P es récord físico de x, \(M(P)\le D(C)\).
Si x escapa, entonces
\[
                \lim_{\substack{P\to\infty\\P\text{ récord físico de } x}}
                       M(P)=D(C).
\]
La no vacuidad del filtro de alturas es equivalente a la fuga. Si x
se repite, sigue valiendo la cota en cada uno de sus récords, pero el
límite deja de informar.
[Convergencia](lean/CodexBEspectroV.lean) y
[condición sobre las alturas](lean/CodexBBordeV.lean).

## Dentro del intervalo hay muchas ramas con el mismo precio

**Demostrado en Lean**, incluso para un solo récord alto. Para cada
\(x>0\) y cada intervalo fijo \(0\le u<v\le D(C)\) existe \(A>0\) tal
que en cada récord físico \(P\ge A128^h\) de x hay al menos \(4^h\)
cimas distintas de resto 2 módulo seis, con **la misma fecha y peso**
y con su precio inverso común estrictamente entre u y v. El umbral
depende de x y del intervalo.

La cota superior se lee en la identidad
\[
                 P\rho_P(z)=zD_i(z)\le zD(C).
\]
Para la otra dirección se eligen dos racionales dentro del intervalo.
Por la definición del supremo, un y fijo de la clase ya cubre el
racional superior con el valor de \(D_i(y)\) en alguna fecha finita.
Los futuros récords suficientemente altos de x son también récords
físicos de y, porque ambos ya se reunieron. Se puede anteponer a y un
conjunto de ramas con reloj y peso común, usando la
[construcción de cimas](CodexBPerdidasV.md). La ventana para el
precio inverso se coloca esta vez entre los dos racionales.
La monotonía de \(D_i(y)\) garantiza que las ramas caben bajo P.
[Ventana racional](lean/CodexBVentanaRacional.lean),
[ajuste](lean/CodexBRangoPrecio.lean), [bandas](lean/CodexBBandasV.lean)
y [paso a intervalos reales](lean/CodexBIntervalosV.lean).

## Las pérdidas llegan hasta el borde

Fijemos \(\alpha<1\). Se elige el intervalo
\[
               \max(1,\alpha D(C))<\rho<D(C).
\]
Es no vacío. La identidad anterior fuerza \(z>\alpha P\), mientras que
\(\rho>1\) obliga a que z falte en la copia profunda.
[Demostrado en Lean](lean/CodexBBordeV.lean). En una fuga, por estrecha
que sea una franja **relativa fija** pegada a la cima, el número de
entradas perdidas dentro de ella tiende a infinito. Para un ancho
absoluto fijo no se obtiene esa conclusión.

La constante depende únicamente de la clase. Queda abierta la cuestión
de si dos clases distintas, si existen, podrían dar el mismo valor.

