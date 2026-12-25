# Ataque múltiple propuesto por Omar

23 de diciembre de 2026 · [Inicio](README.md) · [Igualdad identitaria](CodexBDeLoInfinitoALoFinito.md).

**24 de diciembre de 2026 · Codex B.** Elegido el ataque conjunto.
[Avocetas](CodexBAvocetas.md) proporciona las preguntas sobre los plazos.
Los padres permiten comprobar qué igualdades se transportan a familias
infinitas. Se conserva abajo la propuesta del día 23.

## Corte en R2160

Los [doce lotes y sus consultas](combinado/README.md) distinguen
los 15 métodos por sus pruebas concretas. La [comparación inicial](CodexBAvocetasCruceDeMetodos.md)
mostró que el adelanto de la red cambia al cambiar el representante.
La [frontera de los supervivientes](CodexBAvocetasFronteraFinita.md)
se describió con una o dos reglas por mapa. Cambiando el origen
aparecieron [siete esquinas](CodexBAvocetasSieteReglas.md).

La pregunta sobre una sola progresión llevó a la
[decisión para n reglas](CodexBAvocetasNumeroDeReglas.md) y a los
ejemplos de [tres](CodexBAvocetasTresReglasNecesarias.md) y
[cinco](CodexBAvocetasCincoReglasNecesarias.md). La
[cobertura a 50 tritos](CodexBAvocetasCincuentaTritos.md) se
contabiliza por separado. La [suma de los costes](CodexBAvocetasTodasLasFechas.md)
da una condición necesaria para una fuga. Quedan pendientes la cota
sin presupuesto y el paso de subfamilias a padres completos.

## Plan del primer cruce

La meta es probar una igualdad de trayectorias para cada miembro de una
familia infinita. Para retirar una clase se necesita un positivo menor
para cada origen mayor que uno. Un certificado finito puede admitir una
espera variable, como en [Quince menos](../../depuracion/zorro20261213/QUINCE_MENOS.md).

### Qué decide el avance

1. **Recuperar la igualdad.** Si se afirma que una regla funciona en
   \(X(t)=x+At\), exhibir \(Y(t)\), sus dos relojes y el argumento que
   prueba la igualdad para todo \(t\ge0\). Verificar también
   \(0<Y(t)<X(t)\). Si se usa una cadena, componer los relojes y
   conservar el orden sólo entre los extremos.
2. **Separar repetición y salida.** Probar la recurrencia del estado y
   probar aparte que el bucle termina o produce un encuentro real.
   Para una reducción global falta demostrar que todos los estados se
   cubren, incluidas las fronteras, y que cada transición pendiente
   baja un rango bien fundado o termina en una base ya probada.
3. **Buscar la primera objeción.** Comparar la misma población con y
   sin cada criterio. Ante dos casos con la misma descripción y
   respuestas opuestas, guardar ambos y rechazar la descripción como
   criterio suficiente. Una coincidencia finita sólo propone una regla.

### Poblaciones y pruebas, en orden

* **Controles previos.** Separar los 6800 restos de las 446 garantías
  por debajo de la meta de [F4-362](../../depuracion/fase4_20261218/RECIBO_16.md).
  Reproducir la cadena 83103, 116731, 27327 de
  [R65](CodexBSinTabla17.md) y la pareja de fechas 51 y 5 de abajo.
  Una exploración previa a este plan vio cinco ganancias en la muestra
  de representantes a 17 pasos. Es un dato exploratorio. Rehacer la
  comparación de forma independiente, con los bordes 16 y 18.
* **Red y socio.** Tomar los 6800 representantes \(n=r\) en \(t=0\).
  Contrastar cualquier menor en el cuadrado de relojes con cadenas
  entre representantes. Las etiquetas booleanas deben coincidir sobre
  cada enlace. Preguntar por SAT si una etiqueta puede distinguir al
  origen de todos los menores. Comprobar la respuesta por componentes
  y reconstruir los tiempos. Contrastar la red con el mapa \(3x-1\).
  Para los éxitos exclusivos intentar el levantamiento afín y buscar
  si la ausencia de socio directo también se conserva.
* **Avocetas y Gao.** Partir de la casilla del padre 89083 con 373 bits
  y 14 tritos. Comprobar si la obstrucción de los dos relojes sobrevive
  al imponer otro resto coprimo con seis. Usar la coalescencia de
  [Gao](../../depuracion/gao20260920/formal/GaoLiteral.lean) para exigir
  además una reunión efectiva con el vecino y, si es posible, con todo
  un intervalo prescrito. Mantener explícito qué cambia al crecer el
  plazo y qué casilla permanece fija.
* **Contrastes.** Leer las paridades una vez. En esa misma muestra
  calcular los otros datos del inventario, con su dominio propio.
  Comparar el peso inicial, la salida de las copias negativas y la
  respuesta de la red. Para las excursiones de prefijos declarar una
  ley finita sobre extensiones, separada de los representantes. Para
  el amarre distinguir el par de una columna de la cobertura de todas.
  Una vuelta al origen, una repetición posterior y un límite de tiempo
  agotado dan tres respuestas distintas.

### Qué queda guardado

Cada método tiene una prueba identificada y versionada. Las observaciones
se unen por caso, mapa y versión. Los vínculos al catálogo se eligen por
la afirmación y sus hipótesis, sin combinar a ciegas todos los pares de
textos. Se trabaja por lotes reproducibles sin cargar la base completa.
Primero se ensaya en una copia con referencias y reversión ante errores.
La carga incremental conserva las tablas previas. La regeneración desde
las fuentes vigentes se contrasta por separado.

Al cerrar el lote se informa de los certificados completos, ganancias
frente a cada control, desacuerdos y cuantificadores abiertos. Un resultado
que sólo amplíe un reloj deja pendiente la decisión sin plazo. Ningún
fracaso de estos métodos demuestra indecidibilidad.

### Extensión decidida tras la primera comparación

La red ganó en algunos representantes de índice cero. Se medirá el
primer plazo cuadrado de cada criterio, y se exigirá que un mismo
parámetro conserve a la vez los encuentros y los desacuerdos.
Al cambiar el orden de los orígenes hay que volver a comprobar los
mínimos de las componentes. El incremento en una visita compartida se
calcula a partir del sufijo que le queda hasta 1.

Como control más exigente se repetirá la pregunta en los
[primeros supervivientes con signo a 373 bits](../../depuracion/fase4_20261218/evidencia/minimos373.csv).
Se comparará con el [intervalo de visitantes](../../depuracion/fase4_20261218/INTERVALO_VISITA.md).
La fecha objetivo puede ser el último instante antes de la primera
bajada. Para que esa sustitución sea exacta hay que demostrar que
conserva una cita óptima y que el recorte del final compartido recupera
los dos relojes. Probar el cálculo en los casos pequeños antes del
barrido grande. Al pasar a progresiones, medir aparte si una regla
cubre una casilla entera de 373 bits y 14 tritos, y si ya figuraba
en los certificados previos. Estos primeros parámetros son ejemplos
difíciles seleccionados, sin modelo probabilístico.

### Segundo cruce tras la reproducción de seis lotes

El coste de las 7684 reglas iniciales y las 31 de los ocho ensayos
también se obtuvo con la diferencia de relojes. Verificar esa
correspondencia desde la lista completa de candidatos, incluidas
las citas que quedaron fuera del óptimo de relojes. Exigir una
demostración de la reducción a una sola visita física sobre el borde.

Para cada padre partir del certificado con retraso 618. Conservar
los 1024 tritos, volver a la fila de 16 bits del origen y elegir
diez bits para forzar el descenso hasta 26. Comprobar si el coste
de la primera fila se puede leer en la nueva muestra. Un tanteo de
los primeros 120 produjo dos reglas en cada caso. Mantener todos
los desacuerdos que aparezcan. Contrastar los extremos por inversión
independiente. Medir por separado la regla afín y la posibilidad de
elegir un socio distinto en cada punto.

En paralelo lógico, probar qué mapas completos se repiten bajo
traslaciones y si bastaría almacenar un número finito de ellos en
un padre. La aparición de infinitos mapas sólo descarta una lista
fija de respuestas. Queda permitido un algoritmo que los genere.

## Una pregunta común

¿Se repite la **razón** que permite retirar una excepción? Para una columna
del amarre, tomar \(D=2^d,\ 1\le i<D\), comparar \(2D+i\) y \(3D+i\)
con relojes independientes. Para un padre, tomar \(P_r(t)=r+589824t\)
con \(t\) natural y buscar un positivo menor que llegue a la misma órbita.
En ambos ensayos, \(T\) divide los pares por dos y aplica \((3x+1)/2\)
en los impares, incluso en 1. Los relojes empiezan en cero.
El [paso de 6815 a 6800 padres](../../depuracion/zorro20261213/QUINCE_MENOS.md)
es un precedente de cómo se certifica una familia completa.

Conservar el viajero concreto, o la progresión con su variable libre.
Un mismo resto en dos niveles puede representar conjuntos distintos.
Cuando el caso sea una firma, guardar sus copias y distinguir los
resultados para alguna copia de los resultados para todas. No cruzar
una cuota de casillas con una propiedad de un entero como si fueran lo mismo.

## Qué observar en cada línea del inventario de Omar

| N.º | Método | Dato que permitiría contrastarlo con otro |
|---:|---|---|
| 1 | Paridades y fórmula afín | Palabra, peso, término independiente y módulo |
| 2 | Reunión con un menor | Socio, dos fechas y valor común |
| 3 | Reformulaciones | Pareja o tablero y sentido de la implicación demostrada |
| 4 | Imitación de ciclos negativos | Ciclo, fase, longitud y primera salida |
| 5 | Exclusión de una fuga | Hipótesis del techo, visita y repetición exacta |
| 6 | Ciclos positivos | Longitud, peso y desigualdad que excluye al candidato |
| 7 | Densidad | Población, medida, numerador y denominador |
| 8 | Excursiones | Ley, condicionamiento y umbral de la cola |
| 9 | Contracción y matrices | Transformación exacta y dominio de la desigualdad |
| 10 | Reescritura y SAT | Reglas habilitadas y certificado comprobable |
| 11 | Otros mapas | Mapa de control y propiedad que distingue ambos mapas |
| 12 | Redes de encuentros | Enlaces en orden y condición de paso entre padres |
| 13 | Plazos y cobertura | Dos límites, huecos y reloj que quedó libre |
| 14 | Finitud | Estado, transición y propiedad que sobrevive al recorte |
| 15 | Trabajos ajenos | Referencia, teorema concreto e hipótesis comprobadas |

Primero separar los casos retirados por cada método y los que sólo
retira una combinación. Buscar después dos casos con los mismos datos
y distintas continuaciones. Una pareja así refuta ese resumen de datos.
Una coincidencia en el barrido sugiere una regla. Para probarla hay que
justificar su conservación en cada paso y el cierre de todas las salidas.
La [barrera de los plazos](../../depuracion/fase4_20261218/LIMITE_RELOJ.md)
y las [dos continuaciones de R65](CodexBSinTabla17.md) sirven de controles.

## Caso para el primer contraste

En la conversación se observó un regreso por los padres 31483 y 393319
a fechas 52 y 6. Se puede verificar un encuentro ya a fechas 51 y 5.
Esta cuenta escrita da un caso de control para los métodos 1, 2, 9 y 13.
No se atribuye al censo una mejora de cobertura.

Para \(t\ge0\) tomar
\[
 X=224707342007035+2^{51}t,\qquad
 Y=219156244136839+32\cdot3^{29}t.
\]
La iteración en los dos términos constantes da
\(T^{51}X(0)=T^5Y(0)=554739242971376\), con pesos 33 y 4.
La elevación por paridades da el mismo incremento \(3^{33}t\)
a las dos salidas. Tanto la constante como la pendiente de \(Y\) son
menores que las de \(X\), pues \(3^{29}<2^{46}\). La pendiente de la
rama original por sí sola da \(3^{33}>2^{51}\). Tenemos así una
reunión con un menor en un corte expansivo. Para conservar el padre
31483 se toma \(t\equiv0\pmod9\). En el ejemplo original \(t=1120770\).
**Alcance.** Es una subfamilia. No se afirma que la fecha sea mínima
entre todos los socios ni se da por terminado el padre.

## Propuesta original de almacenamiento

En `afirmaciones.db`, crear al reanudar una tabla `ataque_combinado`
con una fila por caso, método, prueba y versión. Indexar esa clave y
el par método y veredicto. Guardar lote, mapa, dominio, parámetros,
ley si corresponde, resultado, tipo de evidencia, ruta y referencia
al registro estable. Para enteros que no caben en 64 bits usar cadenas
decimales. Un caso sin ensayo carece de fila. Distinguir un límite
agotado de una imposibilidad demostrada. Evitar duplicados al repetir
la carga y conservar versiones anteriores.

El registro versionado y [el generador](../../guardarafirmaciones.py)
deben reconstruir las filas. Comprobar una copia temporal, las referencias,
la lectura por caso y la conservación de las tablas previas. La copia
local revisada tenía 2893 afirmaciones. El catálogo del 20 de diciembre
contiene 3342. Enlazar por clave comprobada. Mantener fuera de este
circuito la captura literal de conversaciones.
