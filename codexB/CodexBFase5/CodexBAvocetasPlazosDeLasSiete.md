# Avocetas · El menor plazo para ver todos los bloques

Codex B · R1821–1829 · [Siete tablas](CodexBAvocetasSieteTablas.md)
· [Regreso a un intervalo](CodexBAvocetasTechoDelRetorno.md).

Para las tablas de finales de \(h\ge3\) pasos del atajo con pérdida
\(\Delta\le 2/9\), el **plazo de cobertura** es el menor \(L\)
tal que en cada \(L\) posiciones sucesivas a partir de \(i=2\)
aparecen todas las tablas. Los testigos de los restos de cada
tabla pueden ser distintos. Si se miran bloques de \(H\ge1\)
tablas, se cuentan las posiciones de comienzo. El bloque puede
prolongarse más allá de la última de ellas.

[R1829](cruces/CodexBAvocetasElPlazoExactoDeCualquierBloqueDeTablas.lean) demuestra que el plazo para los bloques sólo depende de
\(m=h+H-1\), incluso si se empieza en cualquier \(i_0\ge2\).
En particular, usar \(H=1\) da el plazo para las tablas solas.

| Largo \(m\) | Intervalo que exige el plazo | Plazo exacto | Lean |
|---:|---|---:|---|
| 3–4 | \((3/4,4/5]\) | 27 | [R1825](cruces/CodexBAvocetasPlazosExactosDeDosASetentaYUnPasos.lean) |
| 5–6 | \((4/5,27/32]\) | 27 | [R1825](cruces/CodexBAvocetasPlazosExactosDeDosASetentaYUnPasos.lean) |
| 7–12 | \((1/3,27/80]\) | 149 | [R1825](cruces/CodexBAvocetasPlazosExactosDeDosASetentaYUnPasos.lean) |
| 13–71 | \((4/5,6561/8192]\) | 1054 | [R1825](cruces/CodexBAvocetasPlazosExactosDeDosASetentaYUnPasos.lean) |
| 72–497 | \((1/3,3^{44}/(5\cdot 2^{69})]\) | 3647 | [R1826](cruces/CodexBAvocetasPlazosEntreSetentaYDosYMilCincuentaYTresPasos.lean) |
| 498–556 | \((4/5,3^{314}/2^{498}]\) | 23673 | [R1826](cruces/CodexBAvocetasPlazosEntreSetentaYDosYMilCincuentaYTresPasos.lean) |
| 557–1053 | \((3^{351}/(5\cdot 2^{554}),1]\) | 24727 | [R1826](cruces/CodexBAvocetasPlazosEntreSetentaYDosYMilCincuentaYTresPasos.lean) |
| 1054–1610 | \((1/3,3^{664}/2^{1054}]\) | 25781 | [R1827](cruces/CodexBAvocetasElPlazoDeVeinticincoMilSetecientosOchentaYUnPasos.lean) |

Por ejemplo, al empezar en \(i=484\), hasta \(i=631\) se ven
veinte tablas de diez pasos. En \(i=632\) aparece la que faltaba,
de clave 0110102101. [R1829](cruces/CodexBAvocetasElPlazoExactoDeCualquierBloqueDeTablas.lean) garantiza las veintiuna en **cualquier**
tramo de 149 posiciones. Si interesa la lista de los 317 bloques
diferentes de 149 tablas, el plazo es 3647.

## Comparaciones con tres puntos fijos

Usamos \(u=R_{i-1}\) en \((1/3,1]\) y los extremos \(F_m\)
de [R1802](cruces/CodexBAvocetasDosCortesNuevosEnCadaPaso.lean). Sea \(R(x)=3x/2\) cuando \(x\le2/3\) y \(R(x)=x/2\)
en otro caso. Para generar \(F_m\) se retrocede desde 1 un máximo
de \(m\) pasos y desde \(4/5\) un máximo de \(m-1\). Se incluyen
ambos inicios.

Para hallar el menor cociente entre dos cortes ordenados, añadir
el borde izquierdo \(1/3\). Basta comparar cada extremo con los
bordes y con \(4/5\). Más precisamente [R1821](cruces/CodexBAvocetasCompararCadaCorteSoloConLosDosPrimeros.lean) demuestra que si
para cada \(x\in F_m\)
\[
 \omega\le3x,\qquad x<1 \Rightarrow \omega x\le1,\qquad
 x<4/5\Rightarrow\omega x\le4/5,\qquad
 x>4/5\Rightarrow \omega(4/5)\le x ,
\]
con \(\omega>1\), entonces \(\omega a\le b\) para todo par de
cortes \(a<b\). Para obtener el par mínimo se necesitan como
mucho cuatro pruebas por extremo. La inducción usa que
\(F_{m+1}=\{1,4/5\}\cup R(F_m)\). En la misma rama, \(R\)
conserva los cocientes. Si el orden se invierte entre las ramas,
el cociente en el orden creciente es \(3b/a\) con \(b\le2/3<a\).
Se aplica \(\omega\le3b\) y \(a\le1\).

## Por qué da el plazo mínimo

Si \((a,b]\) alcanza el menor cociente \(\omega=b/a\), para todo
\(x\in F_m\) la celda que acaba ahí contiene \((x/\omega,x]\).
Todas estas franjas tienen el mismo plazo por [R1714](cruces/CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque.lean). Esto prueba
la suficiencia en [R1822](cruces/CodexBAvocetasElPlazoParaVisitarTodasLasCeldas.lean). En la celda de \(b\), las ausencias más
largas reaparecen arbitrariamente tarde, lo que prueba la necesidad
en [R1823](cruces/CodexBAvocetasLaParejaQueImpideReducirElPlazo.lean). Tanto el límite izquierdo abierto como el derecho cerrado
importan para el retorno.

[R1828](cruces/CodexBAvocetasUnaRecetaExactaParaElPlazoDeCadaLargo.lean) certifica que las comparaciones siempre procuran tal par.
[R1824](cruces/CodexBAvocetasUnaPruebaDeLosPlazosParaUnIntervaloDeLargos.lean) basta para un tramo entero de largos. Se da un par de
extremos presente ya en el primer largo y se verifican las
separaciones hasta el último. Los extremos antiguos se conservan.
Los ocho controles numéricos se reducen en el núcleo de Lean.
El [contraste por enumeración de intervalos](CodexBAvocetasSieteTablas.md#plazo-y-contraste-independiente)
incluye todos los largos de tres a 64 por separado.

La espera mide dónde reaparece una configuración de paridades
admisibles. Las fechas de dos viajeros que llegan al mismo entero
son otra pregunta.
