# Qué se conserva cuando se unen dos V

Codex B · 21 de diciembre de 2026 · [Relaciones](CodexBRelaciones.md) · [La pizarra](CodexBPizarra.md) · [Plazos](CodexBPlazo.md)

Se usa el mapa clásico \(C\) de Collatz que sigue tras llegar a 1.
Una V es un \(v=6k+4\). Sus dos entradas son \(2v\) y \(2k+1\).
Que dos números sean de la misma clase significa que sus futuros
se cortan, con las fechas libres. No se presupone que lleguen a 1.

## Un viajero, dos viajeros y una V

Todo \(6k+4\) recibe a \(8k+4\) y \(8k+5\) en tres pasos. Para
\(k>0\) se prueba que es el primer encuentro aun dejando variar
las fechas de los dos. Para \(k=0\) el 4 ya estaba en la V al
comenzar. [Los dos brazos](cruces/CodexBParejaDeCadaV.lean).

Escribir \(F(x)=\{C^i x:i\ge0\}\). Una V \(v\) representa a un grupo S
cuando
\[
                F(v)=\bigcap_{x\in S}F(x).
\]
Esto conserva **cada destino común**, incluidas las posibles vueltas
de un ciclo. Si dos grupos tienen representantes y esos representantes
comparten clase, se pueden unir. En una lista finita no vacía de V basta
probar que cada elemento es de la clase del primero. La elección de la
menor V que satisface la igualdad da un nombre único independiente de
las agrupaciones. Encontrar ese menor sin una cota para la primera
repetición es otra cuestión.

**Demostrado en Lean.** [Unión](cruces/CodexBUnionDeV.lean) ·
[Orden](cruces/CodexBOrdenDeUnion.lean) ·
[Listas](cruces/CodexBListaDeV.lean).

## Basta conservar dos miembros

Para **cualquier función** y cualquier grupo S no vacío con un destino
común, elegir como referencia \(a\in S\) a quien se quiera. Hay un
\(b\in S\) tal que **cada** destino común del par es destino común de
S y viceversa. Esto vale incluso si S es infinito.

Para verlo, tomar el primer punto de la referencia que todos visitan.
Si es el inicial, sirve \(b=a\). En otro caso algún b se pierde el
punto inmediatamente anterior. Si hubiese llegado a un punto aún más
temprano de a, habría visitado también ese anterior. Por tanto el
futuro que comparten a y b empieza en el punto elegido, salvo
repeticiones que dejan el mismo futuro.

Hay un certificado finito útil. Si cada miembro toca la referencia
dentro de D pasos de cada uno, en la referencia se toma la última de
las primeras posiciones de contacto. Todos alcanzan ese punto en
a lo sumo \(2D\) pasos. El par que lo determina recupera la intersección
de futuros sin límite temporal. Para construir el certificado todavía
hay que verificar los contactos del resto con la referencia.

La hipótesis de un destino común importa. En la función \(n\mapsto n+1\)
cualquier pareja se encuentra, pero ningún punto es visitado por todos
los naturales. El criterio exacto es que las primeras posiciones de
contacto sobre la referencia estén acotadas.

**Demostrado en Lean.** [Dos representantes](cruces/CodexBDosRepresentantes.lean)
· [Certificado](cruces/CodexBPruebaPorReferencia.lean)
· [Límite para grupos infinitos](cruces/CodexBLimiteDeGrupos.lean)
· [Aplicación a las V](cruces/CodexBReferenciaDeV.lean).

## Si casi todos pasan por un vórtice

Sea \(v>0\) una V. En los positivos que comparten clase con v, los que
no visitan v tienen densidad cero en cada progresión fija **si y sólo si**
v es periódico para C o **v es 16**. En la clase de 16 se pierden
exactamente 1, 2, 4 y 8. En particular 16 no está en un ciclo. Si
se exige que pasen todos sin excepción, sólo sirven los puntos de un
ciclo. Aquí «casi todos» se refiere a la clase. La densidad de cada
clase positiva es la misma en todas las progresiones fijas y es
estrictamente positiva.

La prueba primero considera el atajo T. Una propiedad que no cambia
bajo T por encima de M tiene densidad común positiva si y sólo si la
cumple algún \(b>M\) no divisible por tres. Se aplica al suceso de
pertenecer a la clase de y sin pasar por y. Cuando y es positivo,
no periódico y distinto de 4 y 8, se construye ese b con \(y<b\le5y\).
Para las excepciones se estudian las entradas a la órbita del 1.
Por último, pasar por \(2y\) en C equivale a llegar a y en T en
una fecha **positiva**. Entre las dos excepciones duplicadas sólo
\(2\cdot8=16\) es una V.

**Demostrado en Lean**, usando la entrada de Banthia para la densidad.
[Propiedad estable](cruces/CodexBPositivoEstable.lean) ·
[Testigo explícito](cruces/CodexBEsquivaPunto.lean) ·
[Atajo](cruces/CodexBPuntoObligado.lean) ·
[Clasificación clásica y cuatro excepciones](cruces/CodexBUveObligada.lean).

## Qué clase de nueves resolvería Collatz

Fijar \(r,u>0\) y tomar los primeros N términos \(r+ui\) con \(0\le i<N\).
Elegir entre ellos una referencia, que puede cambiar con N. Comparar
cada viajero con la referencia, dejando a ambos los primeros
\(2\lfloor5\log_2(r+uN)\rfloor\) pasos clásicos, incluido el inicio.

Son equivalentes los enunciados siguientes.

1. Todos los enteros positivos llegan al 1.
2. Para cada \(\varepsilon>0\), hay tamaños N arbitrariamente grandes
   en los que **una sola referencia** reúne más de \(1-\varepsilon\)
   de los N viajeros bajo ese plazo.

Basta una progresión. Sirven en particular las V \(54i+22\) de
[las dos parejas](CodexBPizarra.md). Si Collatz es cierta, la primera
referencia ya sirve en el límite por [el plazo de cinco](CodexBPlazo.md).
Si falla, hay dos clases disjuntas de densidad positiva. Cualquier
grupo que comparta clase se pierde al menos una. Se deduce una
separación positiva independiente de la progresión, de la referencia
y del plazo, una vez que N supera un umbral que puede depender de la
progresión. La obstrucción sigue siendo válida sin imponer plazo alguno.

**Demostrado en Lean.** [Reloj común](cruces/CodexBGrupoLogaritmico.lean)
· [Brecha y equivalencia](cruces/CodexBUnSoloGrupo.lean).

**Abierto.** Falta la existencia de ese grupo de proporción arbitrariamente
próxima a uno. [Reunir casi todas las filas por separado](CodexBFilasGao.md)
permite que a cada fila le corresponda una clase distinta.
