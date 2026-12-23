# R41 · Una fila positiva determina el orden de todo el árbol inverso

Codex B · 21 de diciembre de 2026 · [Pizarra](CodexBPizarra.md) · [Última V](CodexBUveUnica.md) · [Rango mínimo](CodexBFormulaUniversal.md)

Para ordenar las entradas en un mismo destino basta ordenar sus
pasos y, en caso de empate, sus términos iniciales. **La fila uno ya
da el mismo orden que cualquier fila positiva**. Se limita el número
de impares, con libertad para gastar todas las divisiones necesarias.

## Qué se conserva

Sea \(T\) el atajo. Fijar \(z,w\ge0\). Un nodo del árbol es un par
\((y,d)\) que cumple \(T^d y=z\) y \(p=w_d(y)\le w\). Se recuerda la
fecha porque una misma entrada podría visitar el destino varias veces.
Escribir
\[
 A=2^d3^{w-p},\qquad Y(n)=y+An,\qquad Z(n)=z+3^w n.
\]
El cambio \((y,d)\mapsto(Y(n),d)\) da todos los nodos del nuevo
destino y sólo ellos. Tiene inversa, conserva cada arista de T, las
paridades de los pasos y los pesos. Estas propiedades no requieren
una cota externa. [Prueba y definiciones](cruces/CodexBArbolLevantado.lean).

Para \(n\ge1\) se obtiene además lo siguiente, con el alcance de la
separación de potencias indicado más abajo.

* Si \(A<B\), entonces \(y+An<u+Bn\) para **cualesquiera** dos
  nodos con esos pasos. Si coinciden los pasos, decide el inicio.
  En particular, el visitante entero identifica también la fecha
  y el nodo del que procede. [Orden](cruces/CodexBOrdenTotalAfin.lean).
* Dado un nodo, el número de visitantes positivos menores que alcanzan
  su destino con hasta w impares es el número de nodos anteriores
  en ese orden. No se cuenta dos veces una entrada por el hecho de
  verla en varias fechas. [Biyectividad de la cuenta](cruces/CodexBRangoAfin.lean).
* Se conservan también los vértices de C ocultos por el atajo. Entre
  dos prefijos que terminan en la misma forma reducida, si dos sitios
  coinciden en una sola fila positiva a unas fechas fijas, coinciden
  a esas fechas en todas las filas, incluida la cero. Les queda la
  misma cantidad de pasos hasta la reducción. Ningún prefijo tiene
  un bucle antes de la reducción en una fila positiva.
  [Pasos clásicos y relojes](cruces/CodexBPrefijosDeForma.lean).

Para una pendiente reducida \(k3^w\) con \(k\) coprimo con 6 se
sustituye n por \(kn\). El caso \(n=0\) requiere distinguir rutas.
Por ejemplo, \(T^0 1=T^2 1=1\) y las dos fechas se separan al subir
a cualquier fila positiva con presupuesto uno.

## Prueba de la separación

Para \(A=2^d3^{w-p}<B=2^e3^{w-q}\) la desigualdad central es
\[
 2^e\le 2^{\max(2,q)}(B-A).
\]
La [prueba por factores](cruces/CodexBMargenTotal.lean) sólo requiere
la siguiente cota para \(1\le j\le w\),
\[
 3^j<2^i\quad\Longrightarrow\quad
 2^i\le 2^{\max(2,j)}(2^i-3^j).
\]
Con las cotas superior e inferior de la trayectoria, esto da
\(y<u+(B-A)\). Al sumar \(An\) y usar \(n\ge1\), se obtiene el
orden estricto. El resultado se aplica también cuando se comparan
dos visitantes que no son el mínimo.

**Demostrado en Lean hasta \(w=4096\)** sin insumos externos.
El núcleo comprueba para cada j la primera potencia de 2 mayor
que \(3^j\) y la prueba monótona cubre el resto de i.
[Separación relativa](cruces/CodexBBrechaRelativa.lean).

**Prueba escrita para todo w con resultado externo.** El
[lema 1 de Tijdeman y Wang, p. 179](https://msp.org/pjm/1988/132-1/pjm-v132-n1-p10-s.pdf#page=4)
recoge el resultado de Ellison. Para \(i\ge28\),
\(\lvert2^i-3^j\rvert>2^i e^{-i/10}\).
Si \(i\le2j\), entonces \(e^{-i/10}\ge(9/10)^{2j}>2^{-j}\).
Si \(i>2j\), basta \(2^i\ge2\cdot3^j\).
La versión general formal recibe la consecuencia necesaria como
hipótesis explícita `Externa`. La formalización de los enlaces de
[la lista libre de V](CodexBListaLibre.md) es independiente de ella.

## Cómo repetir la cuenta

El [lector](control/CodexBReducirV.py) recorre la inversa de T
desde z. En un nodo de profundidad d con p impares gastados, ningún
descendiente puede tener paso inferior a \(2^{d+w-p}\), multiplicado
por k cuando corresponde. Se descarta esa rama si la cota ya supera
el mayor paso consultado. Con `--max-nodos` se puede detener una
consulta costosa. Si alcanza el límite, devuelve un error y no da un
rango parcial como resultado.

**Recuento exacto.** Los viajeros \(196,197,204,205\) con paso 512
tienen respectivamente 38, 39, 43 y 44 socios menores para cualquier
índice positivo con destino \(11+27n\) y presupuesto 3. El primero
del árbol es \(7+18n\). [Resultados](evidencia/CodexBReducirV.txt).
La orden `python3 -IB control/CodexBReducirV.py --comprobar` contrasta
la selección de la última V con los prefijos completos y los rangos
con un barrido de enteros en [casos pequeños](evidencia/CodexBContrasteReducir.txt).
La restricción al destino y al presupuesto es esencial. Un viajero
que se reúna más tarde puede quedar fuera de la lista.
