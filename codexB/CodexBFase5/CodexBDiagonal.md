# Una copia por nivel

[Inicio](README.md) · [Por qué existe la regla local](CodexBLimite.md) · [El mismo entero en los dos caminos](CodexBMismoNombre.md)

## Qué habría que ver

Fije un solo \(x\equiv1,3\bmod6\). Escriba \(\pi(X)\) para su periodo
exacto bajo L si vuelve, e infinito en caso contrario. Aumente a la
vez los bits y tritos conservados en \(X=x+2^J3^K t,\ t\ge1\).

**Demostrado en Lean.** Hay exactamente dos posibilidades.

* \(L_*^j x=x\) para algún j positivo. Para el menor j de ese tipo,
  \(\pi(X)=j\) para todas las copias con J y K suficientemente grandes.
* El centro nunca vuelve bajo \(L_*\). Entonces para cada N existe
  \(k(N,x)\) tal que **todas** las copias con \(J,K\ge k\) satisfacen
  \(\pi(X)>N\). Esta es la propiedad \(\mathcal D(x)\).

No puede haber oscilación entre dos periodos finitos distintos a
precisión arbitraria. En el segundo caso, para todo J,K suficientemente
grandes hay ejemplos con **periodo finito mayor que N** en la clase
de cualquier positivo elegido. El mismo X puede conservar a la vez,
durante un prefijo prescrito, tantos bits y tritos de los nombres y
de las cimas de \(L_*^i x\) como se quiera.
[Dicotomía](lean/CodexBDicotomia.lean) y [prefijos](lean/CodexBTramoLocal.lean).

El conjunto de centros del segundo caso es, en cada clase de T
sin repetición, un único camino de \(L_*\) que comienza en el
permanente por precio. En las clases que repiten está vacío.
Por tanto **hay una fuga si y solo si existe algún centro del
segundo caso**. Esto no excluye por separado los ciclos positivos
distintos de la vuelta de 1.

## Cómo se prueba

Las [leyes afines](CodexBLimite.md) para \(L^j\) dan
\(L^j(x+at)=L_*^j(x)+bt\) para t positivo, con pasos a,b
divisores de potencias de seis. Si hay retornos en j pasos a
precisiones arbitrarias, la igualdad de dos funciones afines para
dos valores distintos obliga a \(L_*^j(x)=x\) y \(a=b\).
Queda por justificar la recíproca.

* Si T no repite desde x, las dos fechas de enlace de x consigo
  mismo son iguales. Al evaluar las dos rutas a esa fecha con
  parámetro múltiplo de una potencia de dos se obtiene \(a=b\).
* Si T repite, por [el certificado común](lean/CodexBPeriodoLocal.lean)
  hay algún periodo m de L válido en todas las copias suficientemente
  precisas. Si \(L_*^j x=x\), iterar m veces la fórmula de \(L^j\)
  lleva \(x+a^m t\) a \(x+b^m t\). Tomando un t suficientemente divisible
  también es un retorno, lo que fuerza \(a^m=b^m\) y por tanto \(a=b\).

Ahora se controlan de una vez todas las fechas hasta el primer retorno
o hasta el corte que se pida. Si hay periodo, la comparación de fechas
de retorno se prolonga a toda la órbita por periodicidad.
[`todos` y `constante`](lean/CodexBPeriodoPrecio.lean).

## Primera lectura finita, sin buscar el periodo completo

Elija incrementos cualesquiera \(d_n>0\) con \(6^n\mid d_n\).
Basta \(d_n=6^n\). Calcule
\[
 r_n(x)=\min\bigl(\{j:1\le j\le n,\ L^j(x+d_n)=x+d_n\}\cup\{n+1\}\bigr).
\]
Cada término es finito. El número \(n+1\) señala que no hubo retorno
hasta el corte. Para cualquier elección de los incrementos, \(r_n\)
se estabiliza en el periodo exacto del centro bajo \(L_*\) o tiende
a infinito. Esta última conducta equivale a \(\mathcal D(x)\).
[`detecta` y `criterio`](lean/CodexBDiagonal.lean).

Para un miembro de un padre y \(n\ge16\), \(x+d_n\) pertenece a la
subfamilia que fija \(n-16\) bits y \(n-2\) tritos adicionales.
Cambiar el centro con n destruiría la conclusión.

## Segunda lectura, solo con enteros de la clase de 1

Para \(n\ge0\) ponga \(J=n+1\), \(s=T^J x\), \(w=w_J(x)\).
Elija el **menor** exponente i que permita escribir
\[
                    2^i=s+3^{w+J}t,\qquad t>0 .
\]
Existe porque \(s\not\equiv0\bmod3\) y se puede ajustar una
potencia de dos a esa clase y aumentar el exponente.
Se usa [la construcción ternaria](lean/CodexBPasoTernario.lean).
Ponga \(X_n=x+6^J t\). En sus primeros J pasos se tiene
\[
 T^J X_n=s+3^w3^Jt=2^i,\qquad T^{J+i}X_n=1.
\]
Cada \(X_n\) es admisible y su periodo de L es finito.
[`primero`, `llega` y `finita`](lean/CodexBDiagonalUno.lean).

Para esta única elección determinista vale
\[
 \exists x>0,\ T^j x\ \text{no se repite}
 \quad\Longleftrightarrow\quad
 \exists x\in\mathcal O,\ \lim_{n\to\infty}\pi(X_n)=\infty .
\]
[`identifica` y `criterio`](lean/CodexBDiagonalUno.lean).
En la fórmula el cuantificador de la izquierda expresa inyectividad
de la trayectoria completa. Todos los números consultados a la
derecha tienen llegada a 1 conocida por construcción.

El exponente puede ser enorme. La elección de la sucesión y del
periodo en Lean es por existencia y unicidad. El argumento da una
búsqueda que termina para cada término y no da una cota uniforme de
coste. La divergencia es una propiedad de la sucesión entera.
Ninguna lista finita de periodos largos confirma una fuga.
