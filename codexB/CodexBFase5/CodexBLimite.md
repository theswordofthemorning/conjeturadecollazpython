# La regla que se lee desde lejos

[Inicio](README.md) · [Techo físico](CodexBTecho.md) · [Precios](CodexBCentro.md) · [El mismo nombre](CodexBMismoNombre.md) · [Una sola copia por nivel](CodexBDiagonal.md)

## Dos caminos en la misma clase

El primer recorrido L se calcula sin elegir una clase de antemano.
En un impar admisible x se busca la primera cima par y se pregunta qué
nombre se retira al abrir esa altura. Para leer el segundo recorrido
se repite esa pregunta en los enteros que tienen los mismos bits y
tritos iniciales que x. El centro x se deja fuera de las consultas.

**Demostrado en Lean.** Para cada \(x\in\mathcal O\) hay enteros
\(a,b>0\), ambos divisores de potencias de seis, y un único
\(y\in\mathcal O\) tales que
\[
                     L(x+at)=y+bt\quad(t=1,2,3,\ldots).
\]
En realidad hay fechas fijas i,j con
\(T^i(x+at)=T^j(y+bt)\) para todo \(t\ge0\), **incluido** el centro.
Por ello x e y están en la misma clase. Los pasos a,b se pueden
multiplicar por el mismo factor. El cociente \(b/a\) y el intercepto
y están determinados. La unicidad se ve cruzando dos progresiones en
dos múltiplos comunes. Definimos \(L_*(x)=y\), `limite` en Lean.
[Forma de una flecha](lean/CodexBFlechaAfin.lean) y
[existencia](lean/CodexBLimiteL.lean).

En cualquier padre que contenga a x se puede tomar
\(a=2^J3^K,\ J\ge16,\ K\ge2\), ampliando el paso común cuando haga
falta. Se observa una subfamilia a \(J-16\) bits y \(K-2\) tritos por
debajo del padre. Las flechas posteriores pueden pertenecer a otros
padres o estar fuera de ellos.

| Propiedad | L en la posición actual | \(L_*\) obtenido de las copias |
|---|---|---|
| Inyectiva | Sí | Sí |
| Conserva la clase de T | Sí | Sí |
| Imagen en una clase que repite | Todos los admisibles | Todos los admisibles |
| Nombre sin anterior en una clase que escapa | El mínimo físico m | El primero por precio v |
| Caminos infinitos en esa clase | Uno, desde m | Uno, desde v |
| Todos los demás nombres | Vueltas finitas | Vueltas finitas |

[Primera columna](CodexBRayo.md) y [segunda columna](lean/CodexBRayoPrecio.lean).
Si existiera cualquier clase que escapara, los dos caminos tendrían
[nombres en común arbitrariamente lejos](CodexBMismoNombre.md).
Se desconoce si siempre \(L(x)=L_*(x)\). La cota del resto afín
impide identificar el orden numérico del árbol pequeño con el orden
asintótico sin una prueba adicional.

## Por qué el intercepto existe en cada entero

El [teorema de las copias](CodexBCopias.md) da una progresión que
**empieza** en el punto certificado. Aquí se necesita una progresión
en torno a **cada** entero fijo, incluidos los que podrían ser
excepcionales para aquel teorema.

### Una cota uniforme de longitud

Fijados x y K, todos los primeros K sitios de \(X=x+D\) son afines en D
cuando \(2^K\mid D\). Por el [lema del visitante](CodexBCentro.md),
para D suficientemente divisible por dos y tres, todos los caminos que
entran por primera vez en cualquiera de esos sitios desde abajo tienen
longitud menor que cierto H independiente de D.
[`prefijo`](lean/CodexBEntornoZona.lean).
Si el máximo es P, el árbol que entra en P es corto, y para D grande
\(P>3^{2H}\). Sí se puede trasladar ese árbol **grande** manteniendo
su orden.

### Cómo escoger el máximo

* Si T desde x **repite**, se toma una vuelta de su ciclo con pendiente
  menor que una mitad. Al aumentar el origen, dos puntos del ciclo
  separados por esa vuelta, que eran iguales en el centro, quedan en
  orden estrictamente decreciente. Por tanto el máximo de cualquier
  plazo fijo está en el prefijo inicial o en la primera de esas vueltas
  una vez que la precisión es suficiente. Se escoge H para ese tramo
  corto. Se amplía entonces el plazo hasta una fecha K de pendiente
  menor que \(2^{-H}\). Con suficiente precisión
  \(2^H T^K X<X\). Todo el árbol que entra al máximo P está por encima
  de \(T^K X\), pues \(P\le2^H z\) para cada nodo z. Se cumple el
  certificado de copia **con cierre**.
  [Prueba](lean/CodexBEntornoCiclo.lean). El periodo y la forma se
  fijan en las copias [alrededor de x](lean/CodexBPeriodoLocal.lean).
* Si T desde x **escapa**, su pendiente tiende a infinito.
  La primera cima de X crece a lo sumo como \(CX\) para un C fijo,
  por la fórmula de la racha impar. Se toma una fecha K con pendiente
  superior a C. Con suficiente precisión el máximo P de ese tramo
  deja la primera cima estrictamente en el interior. Basta trasladar
  los cortes interiores para leer la flecha de X. La misma idea admite
  cualquier C fijo requerido para leer una flecha que termine en X.
  [Cima](lean/CodexBCimaAfin.lean), [base](lean/CodexBBaseLocal.lean)
  y [arista interior](lean/CodexBAristaLocal.lean).

### Deshacer el incremento de cada nodo

Se toma una primera copia suficientemente grande \(X=x+a\) con
\(a=2^{K+1}3^H r\), donde r es una potencia de seis con la precisión
necesaria o un divisor adecuado. La llegada de X en i pasos da
\[
 P=T^i x+3^H A,\qquad A=2^{K-i+1}3^{w_i(x)}r.
\]
Cada nodo Y llega a P en \(j<H\) pasos. Mediante la
[resta de fase 4](../../depuracion/fase4_20261218/lean/RestarPar.lean)
se recupera un centro positivo y, con \(w=w_j(Y)=w_j(y)\),
\[
              Y=y+2^j3^{H-w}A,\qquad T^j y=T^i x .
\]
La paridad y el residuo módulo tres coinciden si r es múltiplo de seis.
Ahora se traslada **desde la copia grande**. Para todo \(t\ge1\)
el nodo correspondiente es \(y+2^j3^{H-w}At\).
Eso basta para obtener la fórmula de la flecha tomando \(Y=L(X)\).
[Proyección](lean/CodexBProyectar.lean) y [flecha](lean/CodexBAristaLocal.lean).

## La flecha inversa y el techo de retiro

Si \(L_*(y)=x\), hay pasos a,b divisores de potencias de seis tales que
\[
                 B_{x+at}=p(y)+bt,\qquad t\ge1.
\]
Aquí \(p(y)\) es la primera cima de y, y B la primera altura donde
el nombre ya no figura como líder. Resulta de combinar las dos
progresiones de las flechas \(L\) y p que salen de y.
[`altura`](lean/CodexBInversaLocal.lean).
Así \(B_X/X\) tiene un límite racional positivo, con primos dos y tres
en numerador y denominador, o bien tiende a infinito. La deducción del
límite es aritmética a partir de la fórmula y del
[criterio de permanencia](CodexBCentro.md).

Un permanente por precio queda fuera de la imagen de \(L_*\) pues
sus copias siguen activas por encima de cualquier altura proporcional
fija. Si x pierde por precio, en cambio, hay un C fijo que retira sus
copias suficientemente profundas. En el caso de fuga se pone el máximo
por encima de ese techo y aparece la flecha anterior en el mismo
árbol. En el caso de ciclo sirve la vuelta cerrada.
[`imagen`](lean/CodexBInversaLocal.lean).

## Por qué no aparece un camino infinito sin principio

Si x no vuelve a sí mismo por \(L_*\) pero tiene un anterior, el
[argumento de las cadenas](lean/CodexBCadenas.lean) en la copia grande
da una alternativa. O se cierra la cadena, lo que también cerraría en
el centro, o se llega a X desde un nombre Y más pequeño.
La comparación \(Y<X\) vale en **todas** las copias posteriores por el
orden del árbol grande. Si sus centros son y,x, resulta que y vence a x
por precio o por desempate, porque ambas rutas se encuentran con las
mismas fechas en todos los múltiplos. Todo el tramo vuelve al centro.
[Orden proyectado](lean/CodexBOrdenLocal.lean).

Se puede repetir el argumento. Cada vez baja estrictamente la cantidad
de predecesores por precio, que es finita en una clase que escapa.
Al terminar se alcanza el único permanente. Se excluye así una segunda
cadena que se prolongue indefinidamente en ambos sentidos.
[Descenso](lean/CodexBPredecesores.lean) y [camino único](lean/CodexBRayoPrecio.lean).

## Qué pasa al repetir la operación

Los pasos de dos flechas afines se pueden ajustar para componerlas.
Por ello \(L^k(x+at)=L_*^k(x)+bt\) para todo k fijo, con a,b que
pueden depender de k. Además la progresión iniciada en cualquier
\(X=x+at\) con \(t>0\) tiene la misma fórmula para todos los
múltiplos posteriores, de modo que \(L_*(X)=L(X)\) allí.
Aplicar otra vez la operación de tomar centros devuelve \(L_*\).

Para cualquier número fijo de pasos, L y \(L_*\) coinciden en **todo
ese tramo** en las copias suficientemente precisas. Si x vuelve bajo
\(L_*\), coinciden durante el recorrido completo de esas copias.
[`dos_reglas`, `toda` e `idempotente`](lean/CodexBCoincidenciaLocal.lean).
Cualquier discrepancia en un entero fijo quedaría aislada al aumentar
la precisión simultáneamente en dos y tres.
