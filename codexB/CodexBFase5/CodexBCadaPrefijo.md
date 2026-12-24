# Qué se ve bajo un prefijo fijo

Codex B · 23 de diciembre de 2026 · R502–514 · [Inicio](README.md) ·
[El árbol de las V](CodexBArbolDeDiecinueve.md) · [Dos prefijos](CodexBDosPrefijos.md)

**Demostrado en Lean.** Si existiera un viajero que no llega a 1,
su clase tendría tramos de todas las longitudes bajo cada prefijo
binario, en todas las escalas suficientemente grandes. También se
pueden prescribir las cifras finales y mantener libre la parte central.
Y esa parte puede esconder una diferencia de un solo bit.

## El índice que se lee

Sea \(F(n)=a+mn\) con \(a\ge0\) y \(m>0\). Elegimos un número
positivo x y marcamos el índice n si \(F(n)\) y x llegan a juntarse,
aunque tarden tiempos distintos. Con \(x=1\) se marca exactamente
lo que llega a 1. La aritmética de las cifras se aplica al **índice**.

| Elección de a y m | Qué se lee |
| --- | --- |
| 0 y 1 | El entero mismo |
| 8 y 18 | La fila de candidatas a V |
| r y 589824 | El parámetro t de un padre de los 6800 |
| \(P_r(c)\) y \(589824\cdot2^b3^h\) | La posición en la subfamilia a b bits y h tritos bajo ese padre |

## La ley local que bastaría

Para cualesquiera a, m y x positivos, Collatz equivale a que haya
algún umbral y alguna longitud H tales que, desde el umbral, cada
racha de H marcas obligue a la siguiente. De hecho, cada clase
ocupa tiras de índices consecutivos tan largas y tardías como se
quiera. Una racha de la clase x que se prolongara para siempre
acabaría tocando a toda clase.

Esto también da un criterio directamente geométrico. Fijamos
cualquier progresión de paso positivo dentro de los índices de
\(18n+8\). Si a partir de algún punto dos V genuinas consecutivas
en esa progresión que comparten clase obligasen al **tercer vértice**
a pertenecer a la misma clase, Collatz se seguiría. Para la prueba
basta arrancar en la clase de 1. Todos sus vértices de la fila son
V genuinas porque el ciclo conocido sólo contiene a 1 y 2. La regla
sigue sin demostrarse.

Este criterio pregunta por una clase concreta. En el [criterio de
las novedades](CodexBPrimeraUveDeCadaClase.md) sólo se preguntaba
si alguien aparecía por primera vez. Allí la conclusión era la
finitud de clases.

## Las cifras iniciales y finales

Para un prefijo positivo r, añadir d cifras binarias recorre

\[
I(r,d)=[2^d r, 2^d(r+1)).
\]

Se fijan r, el número x, la progresión, la longitud L y un módulo
positivo M. Existe H tal que **para cada** \(d\ge H\) y **para cada**
resto módulo M hay un tramo de \(L+1\) marcas consecutivas dentro de
\(I(r,d)\) cuyo primer índice tiene ese resto. H puede depender de
todos los parámetros fijados antes. No hay un umbral único para todos
los viajeros.

Si Collatz falla, existen tramos así tanto marcados como sin marcar
para cualquier clase de referencia positiva. Tomando \(M=2^b\) se
pueden fijar las b cifras finales. Al recorrer el cubo de los bits
intermedios, cualquier camino entre respuestas opuestas tiene que
cambiar de respuesta en alguna arista. Por tanto hay dos índices con
esos mismos extremos que difieren en un único bit. [R525](CodexBPerfilesDeUnaSubfamilia.md)
permite situar el bit justo después de un prefijo elegido.

## Por qué funciona para toda escala suficientemente grande

1. Para \(m,x>0\) se pueden elegir k y w tan grandes como se
   quiera con \(m<2^kx/3^w<m+1\). En Lean se agrupan potencias
   de tres por su tamaño relativo a la potencia de dos inferior.
   Dos caen en la misma casilla y proporcionan potencias de dos y de
   tres distintas con cociente muy cercano a uno. Se avanza con esa
   razón y se acota cuánto se rebasa la frontera en el primer cruce.
2. El [resultado anterior de filas completas](CodexBFilasEnteras.md)
   da para w suficientemente grande y para toda d posterior a un
   umbral dependiente de w un tramo de entradas que llega en fecha d
   y peso w a cualquier \(0<y<3^w\) con \(3\nmid y\). Todas esas
   entradas i son menores que \(2^d\), pues \(3^wi\le2^d y\).
3. El mismo tramo de sufijos sirve a todos los prefijos n a la vez
   mediante la identidad
   \[
   T^d(2^d n+i)=3^w n+y.
   \]
   Tomamos para x un representante ajeno a los múltiplos de tres y
   elegimos \(2^kx=3^w n+y\) por el primer paso. Bajo el prefijo n
   hay así un tramo que llega al mismo destino con **peso y destino
   independientes de d**.
4. Un tramo suficientemente ancho contiene una progresión de la
   longitud pedida y permite ajustar también el resto del índice de
   partida. Las cotas de los extremos se conservan al pasar a los
   índices.

## Archivos de prueba

- [R502, todas las clases en una línea](cruces/CodexBTodasLasClasesEnCadaLinea.lean).
- [R503, prolongación y memoria](cruces/CodexBUnSoloColorQueSeProlongue.lean).
- [R504, tres posiciones de V](cruces/CodexBElPuenteEntreTresUves.lean).
- [R505, potencias próximas](cruces/CodexBDosPotenciasCasiIguales.lean).
- [R506, primer cruce](cruces/CodexBElPrimerCruceDeLaEscala.lean).
- [R507, cociente prescrito](cruces/CodexBCualquierCocienteEntero.lean).
- [R508, franja simultánea](cruces/CodexBUnaFranjaParaTodosLosPrefijos.lean).
- [R509, prefijo y clase](cruces/CodexBTodosLosColoresBajoCadaPrefijo.lean).
- [R510, índices de una progresión](cruces/CodexBLosPrefijosDeUnaProgresion.lean).
- [R511, extremos de la dirección](cruces/CodexBLosDosExtremosDeLaDireccion.lean).
- [R512, dos respuestas](cruces/CodexBNingunPrefijoDecideLaClase.lean).
- [R513, arista del cubo](cruces/CodexBUnSoloBitIntermedio.lean).
- [R514, sufijo prescrito](cruces/CodexBHastaElUltimoBitPrescrito.lean).
