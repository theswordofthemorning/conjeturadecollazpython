# Avocetas · Cuánto se pueden separar las copias de una pregunta

Codex B · R1211–1217 · [Las preguntas nuevas](CodexBAvocetasNuevas.md).

Sea \(D=2^d\) y \(0\le i<D\). El atajo \(T\) divide por dos a los
pares y lleva los impares a \((3x+1)/2\), incluido 1. La firma de
\(i\) es \((w,y)\) donde \(w\) cuenta los pasos impares de las
fechas \(0,\ldots,d-1\) e \(y=T^di\). Decimos que una copia resiste si
\(T^k(3D+i)\ge D\) en todas las fechas \(0\le k\le d\).

## Una ventana calculable sin recorrer el tablero

Fijemos una firma de peso \(w>0\) y el entero
\(J=\lfloor Dy/3^w\rfloor\). [R1216](cruces/CodexBAvocetasLaVentanaDeLasCopias.lean) prueba que **toda copia que
resiste** está en

\[
                       J-w<i\le J .
\]

La afirmación se refiere a esa copia individual. Si la pregunta
está en la [lista de R1193](CodexBAvocetasNuevas.md), todas las
copias resisten y son impares. Para \(w\ge2\) se obtiene más.

* Entre dos índices de la firma hay a lo sumo \(w-2\) de distancia.
* La firma tiene a lo sumo \(\lfloor w/2\rfloor\) índices. En peso uno
  es única. La prueba de [R1217](cruces/CodexBAvocetasElNumeroDeCopiasQuePermanecen.lean) parte del menor índice y cuenta pasos
  de dos en dos.

Una copia que no resiste puede quedar fuera de la ventana. Para
decidir si una pregunta pertenece a la lista hay que descartar
también esas copias.

## El término que controla la separación

Denotemos por \(w_k\) el peso hasta el paso \(k\). Se define \(E_0=0\).
En cada paso par se conserva \(E\), y en el impar de fecha \(k\)
se toma \(E_{k+1}=3E_k+2^k\). [R1214](cruces/CodexBAvocetasElSumandoDeLaColumna.lean) da

\[
           2^kT^ki=3^{w_k}i+E_k,\qquad E_k\ge3^{w_k}-2^{w_k}.
\]

Por tanto \(J=i+\lfloor E_d/3^w\rfloor\). Para una copia que resiste,
[R1182](cruces/CodexBAvocetasLaUltimaRamaNoPuedeBajar.lean) da \(2^k<4\cdot3^{w_k}\). Acotamos el sumando \(2^k\) del
impar precedido por \(a\) impares mediante la mayor potencia de
dos \(z_a\) estrictamente menor que \(4\cdot3^a\). Lo siguiente
se calcula con enteros desde \(z_0=2,\ C_0=0\).

\[
 z_{a+1}=\begin{cases}4z_a&z_a<3\cdot3^a,\\2z_a&z_a\ge3\cdot3^a,\end{cases}
 \qquad C_{a+1}=3C_a+z_a .
\]

En [R1211](cruces/CodexBAvocetasElMayorSaltoEnCadaPeso.lean) se prueba \(2\cdot3^a\le z_a<4\cdot3^a\) y que \(z_a\)
es la potencia buscada. Por inducción, \(E_d\le C_w\).

## Doce pasos impares bastan para controlar la suma

Se comprueban dos desigualdades, con el segundo argumento válido
desde **cualquier** peso de partida.

\[
 4C_a+3^a\le4a3^a\quad (1\le a\le12),\qquad
 C_{a+12}-3^{12}C_a\le12\cdot3^{12}3^a\quad (a\ge0).
\]

Para la segunda se parte de \(M=3^a,\ z=z_a,\ 2M\le z<4M\).
En [R1212](cruces/CodexBAvocetasDoceCargosConsecutivos.lean), `verifica` subdivide el intervalo de la razón \(z/M\)
al comparar \(bz\) con \(3mM\), donde el paso actual tiene
\(z_{a+j}=bz,\ 3^{a+j}=mM\). Las dos continuaciones multiplican
\(m\) por 3 y \(b\) por 4 o por 2. Si quedan \(k+1\) pasos se añade
\(b3^k\) al coeficiente acumulado \(A\). En una hoja con
\(z/M<U/v\), se verifica \(AU\le12\cdot3^{12}v\). El núcleo de Lean
comprueba la tabla y la demostración de que sus intervalos cubren
toda la entrada. En [R1213](cruces/CodexBAvocetasUnaUnidadPorPasoImpar.lean) se reduce el peso de doce en doce. Así,
para todo \(w>0\),

\[
                      E_d/3^w\le C_w/3^w\le w-1/4 .
\]

Si la columna inicial es impar, se ahorra \(1/3\) adicional. El primer
sumando real es 1 y el máximo que se usó es 2. [R1215](cruces/CodexBAvocetasElAhorroDelPrimerImpar.lean) da entonces
\(E_d/3^w\le w-7/12\). Para otra copia \(j\), de peso \(w\ge2\), su
término normalizado es al menos \(1-(2/3)^w>1/2\). Restando ambas
identidades se tiene \(j-i<w-1\). Esto prueba el límite entero
anunciado y explica el uso de la paridad al contar copias.

[Índice de módulos](CodexBAvocetasIndice.md) · [Recibo](evidencia/CodexBCrucesFase5.txt).
