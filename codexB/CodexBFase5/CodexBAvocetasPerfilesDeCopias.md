# Avocetas · Un mapa finito de todas las copias con igual número de pasos pares

Codex B · R1218–1234 · [La ventana de las copias](CodexBAvocetasDistancias.md) ·
[Lista de preguntas](CodexBAvocetasNuevas.md).

En \(0\le i<2^d\), el atajo \(T\) divide los pares por dos y toma
\((3x+1)/2\) en los impares. Se incluye el cero para las palabras
auxiliares. Sea \((w,y)\) la firma de \(i\), con \(w>0\) pasos
impares en las primeras \(d\) fechas e \(y=T^di\). Escribimos
\(s=d-w\) para el número de pasos pares.

## El resultado

El **perfil de copias** de la columna guarda, para cada \(j\) de
esa misma firma, dos enteros. El primero cuenta los pares que
preceden al primer paso impar de \(j\), es decir, \(v_2(j)\).
El segundo es el desplazamiento con signo \(j-i\).

**Todos los perfiles con \(s\) fijo, en todas las alturas, aparecen
ya en alturas a lo sumo \(s+(s+1)^3\).** Se conserva la multiplicidad
exacta, la paridad de cada copia y la respuesta a si la firma aparece
por primera vez en su piso. Lo prueban [R1233](cruces/CodexBAvocetasElPerfilDeTodasLasCopias.lean) y [R1234](cruces/CodexBAvocetasUnRepresentanteDeAlturaAcotada.lean).

El recorte es explícito. En la palabra de paridades de la columna,
cada racha de unos se trunca por separado a \((s+1)^2\) unos. Se
mantienen los \(s\) ceros. Para un \(s\) fijo alcanza con considerar
a lo sumo \(((s+1)^2+1)^{s+1}\) listas de longitudes, incluida la
lista de sólo ceros. La tabla de estados permite evitar ese producto.

**Alcance.** La nueva columna se compara en su propio piso. La
igualdad es entre conjuntos de desplazamientos y números de pares
iniciales. Los valores \(w,y\) pueden cambiar. En particular, hace
falta comprobar aparte si las copias resisten y si las dos salidas
se reúnen. El parámetro \(s\) sigue sin cota.

## Leer una palabra

Antes de cada impar se anota cuántos pasos pares lo precedieron.
Se leen los números **desde el último impar hasta el primero**.
Así se obtiene una lista no creciente de \(w\) letras entre 0 y
\(s\). Para el índice 3257 en altura 13, las paridades en orden
temporal son `1011010011101` y la lista es
\([5,4,4,4,2,1,1,0]\). La copia 3259 tiene
\([3,3,3,3,1,1,0,0]\).

Sea \(E(l)\) el término aditivo de esa palabra. [R1218](cruces/CodexBAvocetasLeerLosImparesEnOrdenInverso.lean) da

\[
 E([])=0,\quad E(a::l)=2^{a+|l|}+3E(l),\qquad
 2^d y=3^w i+E(l).
\]

[R1222](cruces/CodexBAvocetasTodaPalabraOrdenadaSeRealiza.lean) y [R1223](cruces/CodexBAvocetasLaUnicidadDeCadaPalabra.lean) demuestran que cada lista ordenada se realiza en un
único índice del tablero de altura \(s+w\). La construcción comienza
en cero y va eligiendo el bit alto que produce la paridad pedida.
Para la unicidad también se puede usar que \(3^w\) es impar y los
dos índices están entre 0 y \(2^d-1\).

## Un entero para comparar dos palabras

Para leer dos letras \(a,b\) se empieza con \(c=0\) en la primera
fecha de lectura y se sustituye

\[
                       c\longmapsto \frac{2c+2^a-2^b}{3}.
\]

Una división inexacta termina la comparación con un rechazo. De
lo contrario el entero siempre queda estrictamente entre \(-2^s\)
y \(2^s\), por [R1221](cruces/CodexBAvocetasLasCotasDelComparador.lean). Si se acaba la lectura, las salidas son iguales
y el estado final es \(j-i\). También vale la recíproca. En el
ejemplo anterior los estados tras cada letra son
\(8,8,8,8,6,4,3,2\).

En efecto, el resultado \(z\) desde un estado \(c\) para listas
\(l,r\) de la misma longitud \(k\) cumple exactamente

\[
                 2^k c + E(l)=3^k z+E(r).
\]

La identidad exige la divisibilidad por tres en el primer paso,
pues tres no divide a \(2^{k-1}\). [R1219](cruces/CodexBAvocetasUnCambioDeEstadoPorImpar.lean) hace la inducción. Si se
parte de cero, restando las fórmulas de los índices se deduce
\(3^w\mid 2^d(y_i-y_j)\). Las dos salidas están entre 0 y \(3^w-1\).
Así se obtiene la igualdad y el desplazamiento en [R1220](cruces/CodexBAvocetasLaDivisibilidadDeLaDiferencia.lean).

Para buscar **todas** las copias a la vez se mantiene un conjunto de
estados \((p,c)\), empezando en \(\{(s,0)\}\). Para cada letra \(a\)
se ensayan todas las \(b\le p\) y se guardan los pares
\((b,(2c+2^a-2^b)/3)\) enteros. [R1224](cruces/CodexBAvocetasElUltimoEstadoRecuerdaLaParidad.lean), [R1225](cruces/CodexBAvocetasBuscarTodasLasPalabrasDeLaFirma.lean) y [R1226](cruces/CodexBAvocetasLasCopiasEnElEstadoFinal.lean) prueban que el
último conjunto es exactamente el perfil. Una firma de peso positivo
es nueva si y sólo si todos esos estados tienen primera coordenada
cero. Una copia par se habría obtenido al duplicar el índice de un
piso anterior.

## Por qué se estabiliza cada racha

Mientras la primera letra es \(a\), la segunda coordenada de lectura
\(b\) puede bajar a lo sumo \(s\) veces. Si se mantiene en \(p\),
la diferencia con \(f=2^a-2^p\) se multiplica por \(2/3\) en cada
paso. Tras \(n\) repeticiones,

\[
                3^n(c_n-f)=2^n(c_0-f).
\]

Para \(n=s+1\), la diferencia inicial tiene valor absoluto
menor que \(2^{s+1}\) y es múltiplo de \(3^{s+1}\). Debe ser cero.
La ruta estaba ya en el punto fijo. Se puede eliminar o repetir ese
trozo sin cambiar ninguno de sus extremos. Véanse [R1227](cruces/CodexBAvocetasConcatenarLasRutasDeCopias.lean), [R1228](cruces/CodexBAvocetasSiNoBajaLaSegundaLetra.lean) y [R1229](cruces/CodexBAvocetasUnaRachaObligaAlBucle.lean).

[R1230](cruces/CodexBAvocetasAcortarLasRachasDePasosImpares.lean) lo aplica en segmentos de \(s+1\) letras. Partiendo del
máximo permitido \(p\le s\), una racha de \((p+1)(s+1)\) letras
contiene un segmento en que la segunda letra no baja, ya que de
lo contrario descendería por debajo de cero. Toda ruta suficientemente
larga admite la eliminación de un paso y la adición de tantos como
se desee. Ambas direcciones importan para conservar todos los estados
posibles, incluso los de copias antiguas. [R1231](cruces/CodexBAvocetasLasRachasDeUnaPalabra.lean) y [R1232](cruces/CodexBAvocetasElRecorteSimultaneoDeLasRachas.lean) aplican el
recorte a las \(s+1\) rachas simultáneamente.

[Índice de pruebas](CodexBAvocetasIndice.md) · [Recibo](evidencia/CodexBCrucesFase5.txt).
