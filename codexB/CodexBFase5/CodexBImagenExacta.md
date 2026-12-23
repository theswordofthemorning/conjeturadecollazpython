# La misma imagen para todas las clases · R143–145

Codex B · 22 de diciembre de 2026 · [Copiar el mapa](CodexBCuartoPiso.md) ·
[Igualdad de filas](CodexBFilasDelMapa.md)

## R143 · Una igualdad de conjuntos infinitos

Para el atajo \(T\), sea \(p_N(x)\) la cantidad de impares en los
primeros \(N\) pasos. **Demostrado en Lean** en
[imagen exacta](cruces/CodexBImagenExacta.lean#L39).

Para todo módulo \(M>0\) existe \(K_0\) tal que para cada \(K\ge K_0\)
existe \(N_0\) tal que, para todo \(N\ge N_0\) y todo \(0\le a<M\),

\[
 \{T^N x : x>0,\ x\equiv a\pmod M,\ p_N(x)=K\}
   =\{z>0:3\nmid z\}.
\]

Se fijan la clase, el número de fechas y el de impares. Todavía se
puede elegir un origen que termine en **cualquier** destino permitido.
El mismo umbral sirve para todas las clases y destinos. \(N_0\)
puede depender de \(K\). Un paso impar deja una unidad módulo 3 y
ningún paso posterior puede perder esa propiedad. De ahí la exclusión
exacta de los múltiplos de 3.

Se obtiene además una selección \(R(a,z)\) de los orígenes tal que,
si \(z<v\), se cumple \(R(a,z)<R(b,v)\) para **cualesquiera** residuos
\(a,b\). Para cada destino hay así un bloque de representantes de todas
las clases. Los bloques se ordenan por destino y el orden vale aun al
cambiar de clase. Véase [la selección simultánea](cruces/CodexBTodosLosResiduos.lean#L52).

### Cómo se obtiene

Escribimos \(M=2^d3^h q\) con \(\gcd(6,q)=1\), y
\(\varphi(q)=3^k s\), \(3\nmid s\).

1. Se consumen los primeros \(d\) bits. El resto de la progresión a una
   fecha \(D\), con peso \(p\), tiene la forma \(A+3^{p+h}q n\),
   \(0\le A<3^{p+h}q\). El origen que da ese término está en el
   intervalo \([B n,B(n+1))\), \(B=2^D3^h q\). Cada bit posterior permite
   elegir la paridad. Véase [la semilla](cruces/CodexBSemillaDeProgresion.lean).
2. Para \(P\ge d\), otros \(P\) pasos permiten alcanzar peso \(P\)
   independientemente del peso inicial. Se hacen \(q-1\) parejas de
   pasos, cada una con exactamente un impar. Si el valor de partida es
   \(x\) módulo \(q\), las dos salidas \(v\), multiplicadas por 4, son
   \(3x+1\) y \(3x+2\) módulo \(q\). La multiplicación por 3 y la de 4
   son permutaciones. Si el conjunto no vacío de residuos alcanzables
   dejara de crecer, la primera imagen contendría también todos sus
   traslados por 1, y ya tendría los \(q\) residuos. Por eso bastan
   \(q-1\) parejas. [Dos órdenes, un peso](cruces/CodexBDosOrdenesUnPeso.lean).
3. Otros \(k\) pasos impares consecutivos fuerzan \(A\equiv-1\bmod3^k\)
   y conservan la cobertura de \(q\), pues el paso impar actúa por una
   permutación en ese módulo. Quedan \(D=d+P+2(q-1)+k\),
   \(p=P+q-1+k\), \(Q=p+h\), \(C=3^Q q\).
   [Cobertura simultánea](cruces/CodexBCubrirSinDesfase.lean).
4. Se fija \(L\ge 2\cdot3^Q s\) con \(2^L\ge6C\). Se va a situar un
   único impar a fecha \(i\) dentro de ese tramo, con la ecuación

   \[
    3(A+C n)+2^i=2^L z .
   \]

   Primero se toma \(j<2\cdot3^k\) tal que
   \(2^j\equiv2^L z+3\bmod3^{k+1}\). Se elige la semilla del paso 3
   con \(3A+2^j\equiv2^L z\bmod q\). Gracias a los tritos finales de
   \(A\), esa congruencia ya vale módulo \(3^{k+1}\).
5. Al elevar la posición a módulo \(3^{Q+1}\), el nuevo exponente vale
   \(j\) módulo \(2\cdot3^k\). Se le suman menos de \(s\) vueltas de
   longitud \(2\cdot3^Q\) hasta dejarlo igual a \(j\) módulo
   \(\varphi(q)\). Esto se puede hacer porque \(3^{Q-k}\) es invertible
   módulo \(s\). Se cumplen a la vez las congruencias para \(q\) y
   \(3^{Q+1}\), con \(i<L\). [Elevación de la posición](cruces/CodexBElevarLaPosicion.lean).
6. Las cotas de \(A\) e \(i\) garantizan \(n\ge0\). Si el destino
   aumenta en al menos uno, la variación del término \(3A+2^i\)
   es menor que \(2^L\). Por tanto aumenta \(n\), y los intervalos
   del paso 1 prueban el orden estricto aun entre residuos diferentes.
   [Final y orden](cruces/CodexBPlazoParaTodoModulo.lean).

La construcción da \(K=p+1=P+q+k\) y \(N=D+L\). Una cota suficiente es
\(K_0=d+q+k\). Ésta es una cota de existencia. Encontrar el umbral
óptimo es una pregunta distinta.

## R144 · Consultar el mapa en dos progresiones arbitrarias

Raíz → padre \(P_r\) → progresión de índice \(t_0+m n\). Si
\(m=2^b3^h q\), se han fijado \(b\) bits, \(h\) tritos y una clase
adicional módulo \(q\). Se permite elegir otro padre y otra profundidad
para la segunda rama. Para usar R143 se toma como destino \(T w\), que
es una unidad módulo 3 y determina al viajero \(w\). Para imponer un
origen mínimo se puede restringir el residuo a un múltiplo mayor del paso.

Dos selecciones con tiempos \(N,K\) y pesos \(P,Q\) dan
\(U(X(w),Y(v))=U(w,v)-(K-N,Q-P)\).
Cualquier vector firmado se puede llevar así al cero, incluso si las
dos progresiones de destino son distintas. Se usan primero los umbrales
de peso y luego los de tiempo. La regla funciona para todos los viajeros
a la vez. [Selección en la progresión](cruces/CodexBImagenExacta.lean#L74)
y [traslado de los vectores](cruces/CodexBLecturaEnDosProgresiones.lean#L37).

## R145 · Por qué hacen falta comparaciones entre ramas

Elíjanse dos progresiones, un viajero \(w\) y un vector \(u\). Hay
parejas \(x,y\) de esas progresiones, ambas idénticas a \(w\) en el
sentido ordinario, con \(u\in U(x,y)\). También hay parejas con el
mismo destino ordinario y \(u\notin U(x,y)\). Basta trasladar el lazo
cero de \(w\) o trasladar el vector imposible \((1,0)\).
Véanse [las dos respuestas](cruces/CodexBDosRespuestasSiempre.lean#L21).

Esto persiste si de cada rama por separado se fija todo lo siguiente
durante cualquier cantidad finita de pasos de la red funcional.

* Primer corte, fecha de cita y grado de entrada en cada paso.
* Los pesos exactos en todas las fechas de 0 a 45 de cada tramo.
* Los valores en esas fechas módulo 9 y módulo cualquier entero positivo
  fijado, que puede ser distinto para cada rama.

Para una rama leída hasta el paso \(d\), con módulo \(m\), basta
conservar el origen módulo \((589824\cdot6^{45})^{d+1}9m\).
Se aplica [la tabla afín](CodexBRedFuncional.md) sucesivamente.
El [registro modular](cruces/CodexBLecturaLocalDeRamas.lean) queda
intacto. Sin embargo se puede invertir la respuesta a la igualdad de
filas, manteniendo ambos viajeros en la clase de 1 y haciéndolos tan
grandes como se desee. [Demostrado en Lean](cruces/CodexBMuroDeDosRamas.lean#L41).

Este muro concierne a dos lecturas **separadas y modulares**. Una
igualdad exacta entre los brazos, sus valores absolutos o el orden entre
los vecinos de una bola son datos adicionales. De ahí la diferencia
con [el ejemplo del viajero 327](CodexBRedFuncional.md), donde se
compararon entre sí dos ramas de la misma bola.

