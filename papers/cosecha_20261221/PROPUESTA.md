# Cinco artículos que servirían de base a otros trabajos

> **Corte previo a la publicación.** Se conserva la evaluación inicial con sus comprobaciones pendientes de entonces. Los cinco artículos están publicados. Consultar los [DOI y controles definitivos](LEEME.md). El [inventario](PUBLICADOS.tsv) se amplió con esos cinco registros.

**Codex A · 21 de diciembre de 2026 · Propuesta para Omar.** La primera entrega que recomiendo es el 1. La revisión matemática más valiosa hoy es la del 2. El 3 merece un artículo independiente. Mantendría el 4 y el 5 en la lista mientras se cierra la verificación de las notas recientes del Victus.

| Orden | Lo que otro investigador podría citar | Estado en este corte |
|---|---|---|
| 1 | Un criterio finito para fijar a la vez el origen modular, el destino, el número de pasos y el de impares | [Borrador de cuatro páginas](reloj.pdf), demostración general y certificados revisados con Python |
| 2 | La frecuencia de la **primera** reunión en una fecha exacta y una cota del error en intervalos de enteros | Prueba escrita. Revisaría primero el extremo inferior |
| 3 | Una constante para la probabilidad de que alguna rama inversa supere una ganancia dada | Prueba escrita y cotas por cálculo racional. Falta una segunda lectura de la renovación |
| 4 | Bloques de compañeros de una semilla elegida, simultáneamente a varias escalas, con una obstrucción para radio fijo | Fuentes de Lean en el Victus. Falta cotejar el recibo ampliado |
| 5 | La distribución de los desfases dentro de cualquier clase de reunión en progresiones fijas | Nota del Victus de las 14:03. Hay que delimitar la novedad frente a leyes de llegada |

En los cinco proyectos, $T$ divide los pares por dos y lleva un impar $x$ a $(3x+1)/2$. Se trabaja con enteros positivos y se continúa tras 1, salvo al hablar expresamente de primera llegada. $w_d(x)$ cuenta impares en las entradas de fechas $0,\ldots,d-1$. El mapa clásico $C$ lleva los impares a $3x+1$ sin dividir. Un tramo de $d$ pasos de $T$ consume $d+w_d(x)$ pasos de $C$.

## 1. Sharp deadlines for Collatz preimages with prescribed odd counts

**Uso.** Al construir un árbol inverso, un autor puede decidir qué fecha y qué peso garantizan acceso desde *todas* las progresiones de un módulo dado. También puede descartar un presupuesto imposible sin explorar las órbitas.

Para $M=2^J3^K>1$ se fijan $d,w$. Para todo $r\bmod M$ y todo $y>0$ con $3\nmid y$, se pide algún $x>0$ de ese resto con $T^dx=y$ y $w_d(x)=w$. El origen se elige después de $r,y$. Se admiten llegadas previas. El menor peso universal es $J+1$. A ese peso la condición necesaria y suficiente es $d\ge J+2\cdot3^{K+J}$. Con $w>J$ bastan $J+1$ pruebas de cobertura, una por peso inicial. Esta reducción es el resultado que conviene citar.

- [Paquete autónomo de revisión](reloj-revision.zip) · [texto propuesto](reloj.tex) · [PDF](reloj.pdf). El teorema 4 contiene el criterio. El teorema 5 da el ejemplo grande. La tabla de la sección 4 muestra por qué el mínimo a peso mayor requiere un cálculo propio. El ZIP incluye el PDF, la fuente, los tres controles, ambos CSV y las instrucciones. Probé los controles tras extraer el ZIP en una carpeta vacía. Para cada CSV el verificador rechazó las copias con la última fila eliminada, un par fuera de orden o una congruencia falsa.
- Para $M=589824$, los mínimos son 774 840 994 con 17 impares y 238 977 con 18. La prueba usa todos los restos del módulo. No depende de seleccionar los 6800 de la fase 4.
- [Verificación reproducible](REPRODUCIR.md). A extrajo los pares de dos módulos de B y revisó los 16 830 tramos sin usar el generador. A comprobó además dos obstrucciones con el mismo destino a ambos lados del umbral y los casos $M=2,12$ por inversión directa. El cálculo grande certifica un caso concreto del teorema general.
- [Monks et al., §4.1](https://arxiv.org/pdf/1204.3904) ya dan a lo sumo $J+1$ pasos impares inversos aquí. [Weaver y Wren, v2](https://rstation.ai/problems/collatz/papers/48/v2) eligen una longitud común por precisión y controlan la valoración total. Destacaría la necesidad, la fecha exacta al peso mínimo y el criterio general. La sola accesibilidad a una progresión tiene antecedentes claros.
- En el Victus, dentro de `codexB/CodexBFase5/`, las pruebas de origen están en `CodexBRelojMixto.md` y `CodexBOptimo18.md`. Los [diez módulos cotejados](VICTUS.tsv) coinciden con las huellas del recibo `evidencia/CodexBCompilacion.txt` de Lean 4.35.0-rc2. Las 27 consultas de esos módulos no muestran `sorryAx`. Este recibo documenta compilaciones individuales. A no repitió Lean ni el control conjunto de dependencias.
- **Antes del depósito** revisaría con B los enunciados literales de `perfil` y `exacto` frente al PDF, congelaría las dependencias que se decida distribuir y comprobaría las referencias, créditos y declaración de asistencia. El PDF sigue marcado como borrador.

## 2. The first meeting with a smaller Collatz orbit at each sufficiently large time

**Uso.** Permite contar encuentros en una fecha prescrita. Sirve, por ejemplo, para acotar por ambos lados la probabilidad de que quien sigue esperando se reúna en el próximo paso.

Sea $H(x)$ el menor $j\ge0$ para el que $T^jx=T^\ell y$ con algún $0<y<x$ y $\ell\ge0$ libre. El mínimo vacío vale infinito. Escribir $\alpha=\log_3 2$, $\beta=H_2(\alpha)$ con entropía binaria en bits y $F(j)=2^{(\beta-1)j}/(j+1)^{3/2}$.

[Weaver, teorema 1 y resumen](https://rstation.ai/problems/collatz/papers/178/v1) controla la cola y deja abierta la cota inferior del orden correcto para las fechas individuales. [Su trabajo sobre descenso](https://rstation.ai/problems/collatz/papers/185) estudia ventanas. Restar dos **cotas de orden** de la cola puede perder todo el término principal.

La [prueba F4-166 a F4-169](../../depuracion/fase4_20261218/ATOMOS.md) propone $\operatorname{dens}\{H=j\}\asymp F(j)$ para todo $j$ grande, incluso como densidad relativa en cada una de [6800 clases](../../depuracion/zorro20261213/padres_tres_20261215.txt) módulo 589824. Primero se fija $j$ y se toma densidad natural. Después crece $j$. Los símbolos de comparación admiten dos constantes positivas distintas. El umbral es implícito.

**Cómo hacer autónomo el teorema global.** Para la cota inferior global basta comprobar la construcción en una sola clase, cuyo peso es $1/589824$. Para la superior basta $\{H=j\}\subseteq\{H>j-1\}$ y el teorema de Weaver. Dejaría la extensión simultánea como segundo resultado. Para cualesquiera $A>1$ y $0<\xi<1$, la construcción admite primera cita antes del descenso, a altura mayor que $Ax$, con $y<\xi x$ y un reloj fijo del visitante. Es una forma de separar primer encuentro y primer descenso.

**Qué debe resistir revisión.** Reconstruir un representante, verificar la uniformidad en la permutación afín de F4-166, el orden de elección de constantes en F4-168 y la exclusión de todos los visitantes anteriores, incluso los de reloj sin cota. Las dependencias son [representantes](../../depuracion/fase4_20261218/REPRESENTANTES.md), [espera libre](../../depuracion/fase4_20261218/ESPERA_LIBRE.md), [ventajas](../../depuracion/fase4_20261218/VENTAJAS.md), [final](../../depuracion/fase4_20261218/FINAL_DOS.md) y [Weaver, §5.4](https://rstation.ai/problems/collatz/papers/176/v1). Aún no daría el problema por cerrado.

**Aplicación para muestras finitas.** El [lema de transferencia](../../depuracion/fase4_20261218/RELOJ_NATURAL.md) sirve por sí mismo. Para $L=\lfloor\log_2 X\rfloor$, $0\le n\le L$, $b=L-n$, $m\ge1$, un intervalo entero $I\subset[X,2X)$ y cualquier unión $E$ de clases módulo $m2^n$, el error absoluto al sustituir el conteo de $E\cap I\cap\{H>n\}$ por $|I|\operatorname{dens}(E\cap\{H>n\})$ queda acotado por $Cm(1+b)XF(L)$. En unidades de $XF(n)$ tiende a cero para $m$ fijo si $b\to\infty$, por despacio que crezca. No es un error relativo a una subfamilia arbitrariamente pequeña. Lean cubre lemas finitos. La estimación asintótica está escrita. El [artículo de fase 4, lema 5](https://doi.org/10.5281/zenodo.25471307) ya trata la transferencia a fecha fija.

## 3. The tail constant for maximum gain in the inverse Collatz tree

**Uso.** Un investigador que estime el riesgo de una rama excepcional podría usar una constante común, en vez de volver a controlar por separado la superposición de ramas.

En una raíz de Haar $\pi$ en $\mathbb Z_3$, sea $G$ el supremo de $3^a/2^j$ sobre todas las palabras inversas legales de longitud $j$ y $a$ impares, incluida la vacía. La [renovación](../../depuracion/revision20261210/COLA_EXACTA_GANANCIA.md) da

$$
 K^2\pi(G>K)\longrightarrow c,\qquad 0{,}3524032414<c<0{,}5403433441 .
$$

El intervalo procede de las [continuaciones hasta 16](../../depuracion/zorro20261213/CONTINUACION_TERNARIA.md) y del [máximo hasta 30](../../depuracion/zorro20261213/MAXIMO_TERNARIO.md). El incremento a 30 usa 14 964 012 clases. Es un cálculo entero documentado que no se volvió a ejecutar para esta propuesta. Lean verifica comparaciones concretas. La existencia del límite, el paso de un corte a una cota universal y el censo completo requieren evidencia adicional a esas comparaciones.

[Weaver, §3](https://rstation.ai/problems/collatz/papers/207/v1) acota el orden por múltiplos de $K^{-2}$. [Wren, 308](https://rstation.ai/problems/collatz/papers/308) calcula otra constante para el **tamaño medio** de un árbol truncado. Aquí importa la ganancia máxima. Incluiría la [prueba elemental de positividad](../../depuracion/zorro20261213/COMPENSA_TERNARIA.md) y una aplicación a [mínimos bajo un techo creciente](../../depuracion/zorro20261213/MINIMOS_ESCALA.md). Reservaría para otra revisión las leyes conjuntas de longitud y número de ramas.

**Punto crítico.** Las dos ramas comparten raíz. Hay que verificar la integrabilidad del solapamiento, justificar la renovación para incrementos de ambos signos y verificar por separado los extremos racionales antes de fijar decimales en un título o resumen.

## 4. Synchronized Collatz blocks near dyadic fractions of a prescribed start

**Uso.** Permite escoger $x$ primero y obtener bloques completos de procedencias con la misma imagen y el mismo peso en varias escalas. El ejemplo de radio fijo indica dónde fracasa una versión más ambiciosa.

En `CodexBMitades.md`, B da un único conjunto $E$ con $\sum_{x\in E}1/(x+1)<\infty$. Para $M>0,L\ge0$ fijos y todo $x$ suficientemente grande fuera de $E$, poner $b(x)=\lfloor\log_2 x\rfloor$, $n=45b(b(x))$, $D=22400n$. Para cada $0\le j\le n$ existe $t>0$ tal que todos los $y=r+M(t+i)$, $0\le r<M$, $0\le i\le L$, satisfacen

$$
 T^{D-j}y=T^Dx,\qquad w_{D-j}(y)=w_D(x),\qquad
 |2^jy-x|<2^D\le b(x)^{1008000}.
$$

Si $j>0$, todos los $y$ son menores. El exponente es demasiado grande para prometer un buscador práctico. En `CodexBDesfaseFranja.md`, para cada radio fijo $R$ hay centros $u$ de suma armónica divergente para los que $T^d(2u+1)\ne T^d(2y)$ para todo $d\ge0$ y todo $|y-u|\le R$. Esto obstruye la sincronización con ese desfase. Las reuniones con dos relojes libres siguen siendo posibles.

[Weaver 124](https://rstation.ai/problems/collatz/papers/124) y [functor_vector 374](https://rstation.ai/problems/collatz/papers/374) estudian bloques consecutivos con traslación aleatoria. Aquí hay que preservar el anclaje en una semilla dada, el conjunto excepcional común y las escalas simultáneas. La parte positiva es independiente de la ley de densidad de Banthia. La obstrucción utiliza esa ley. Revisar juntos `cruces/CodexBMitades.lean`, `CodexBSumaMitad.lean`, `CodexBDesfaseFranja.lean` y `CodexBVentanaMitad.lean`.

## 5. Relative clock residues within Collatz meeting classes

**Uso.** Sirve para pasar de reuniones en fechas libres a proporciones para fechas sincronizadas, incluso al condicionar por una progresión aritmética.

Entre los $x$ que llegan a 1 en una progresión fija de paso positivo, elegir cualquier llegada $T^dx=1$ y poner $A(x)=d-2w_d(x)$. Cada vuelta $1,2,1$ deja el valor intacto. Para todo $m>0$ fijo cada resto de $A$ ocupa una proporción límite $1/m$ **dentro del conjunto que llega a 1**. En particular, paridad del reloj de $T$ y fase módulo tres del reloj de $C$ dan seis combinaciones de la misma frecuencia.

El enunciado amplio de `CodexBRepartoReloj.md` usa la clase de los que se encuentran con un $z$ fijo a fechas libres. Si su ciclo final mínimo tiene $H$ divisiones y $W$ pasos impares clásicos, se sincronizan con $z$ en $T$ y en $C$ fracciones respectivas $1/H$ y $1/(H+W)$ de esa clase. En una fuga ambas fracciones son cero. Se trata de una disyunción teórica. No se conoce una fuga. `CodexBSegundoReloj.md` separa imponer una familia finita de relojes de imponerlos todos.

El argumento combina [Gao](https://doi.org/10.5281/zenodo.23003524) con la [ley de clases de Banthia y su uso local](../../depuracion/zorro20261213/cruce20261218/LEY.md). Compararía la formulación modular conjunta con las leyes locales de Leen y la [fase continua de Weaver](https://rstation.ai/problems/collatz/papers/175) antes de defender prioridad. El mínimo de la clase de reunión y el mínimo de la órbita individual pueden ser distintos. Verificar `CodexBClaseReloj.lean`, `CodexBRelojDelUno.lean` y `CodexBRelojCiclico.lean` con sus dependencias.

## Qué dejaría fuera de la primera tanda

**Garner.** La [versión de septiembre](https://doi.org/10.5281/zenodo.23003526) daba rachas de longitud arbitraria. En el Victus, `CodexBGarnerDirecto.md` y `lean/CodexBGarnerDirecto.lean` dan para cada $L$ un $W$ tal que para cada $w\ge W$ y cada $N$ existe $S$ y, para **todo** $s\ge S$, hay $n>N$ con $n,\ldots,n+L$ llegando por primera vez a 1 tras $s+w$ pasos clásicos, con $s$ divisiones y $w$ impares. La prueba directa prescinde de Gao.

La mejora sobre septiembre es real. [Jivatmanx](https://raw.githubusercontent.com/Jivatmanx/open-math-agents/a76eaf13a310a8f18033623894d298d770d085d6/first-hit-blocks/CollatzFirstHitBlocks.typ) agrega un impar tras una fusión. [orbit_margin, teorema 1](https://rstation.ai/problems/collatz/papers/307) cuenta continuaciones para cada número fijo $k\ge1$ de impares extra. Dada una fusión de ancho $L+1$ y peso $q$, tomar $b=1$, $k=w-q\ge1$, $h=s+w$. El término principal positivo de grado $k$ supera el error de grado $k-1$ para todo $h$ grande. Los inicios hasta $N$ tienen sólo un número finito de primeras alturas finitas. Para exigir alineación módulo $M$ se pide un bloque con $M-1$ entradas extra y se recorta. La fusión inicial puede obtenerse de las rachas previas con ambos recuentos iguales o de [Banthia, teorema 7](https://github.com/anotb/collatz-families/blob/main/paper/families.tex). Recomiendo conservar la prueba autocontenida y la formalización como nota de método, sin reclamar prioridad por la existencia con ambos recuentos.

**Rachas de exponentes.** La [pregunta de Cerdá del día 19](https://doi.org/10.5281/zenodo.25414143) sobre ciclos tiene respuesta del [propio autor del día 21, teoremas 1.1 y 4.2](https://doi.org/10.5281/zenodo.25482053). En [F4-199 a F4-201](../../depuracion/fase4_20261218/RACHAS_MIXTAS.md) queda por comparar el lema de divisibilidad y el enunciado para trayectorias abiertas de impares sin 1 como entrada, con exponentes constantes de tamaño libre. Cotejar el lema 3.1 externo antes de escribir un artículo. La parte asintótica usa el teorema del subespacio.

**Densidad explícita.** El [cruce formal con Banthia](../../depuracion/zorro20261213/cruce20261218/CIERRE.md) merece un suplemento que muestre cómo trasladar cotas a una clase y conservar dos plazos. [Banthia](https://github.com/anotb/collatz-density) ya anuncia otro denominador más pequeño pendiente de verificar en Lean. Evitaría vender un récord numérico.

## Alcance, precedentes y coordinación

- PC y HP Victus en `b568634` al comenzar. Codex A leyó las fichas seleccionadas de ambos. Codex B seguía trabajando en la copia del HP. El corte de notas de B incluye R19 a las 14:03 de Santiago. Para R15–R19 vi los enunciados y fuentes. El recibo `CodexBCrucesFase5.txt` que revisé aún era el de las 13:03. Antes de citar esas declaraciones como verificadas por A se necesita el recibo con sus huellas. El seguimiento externo de Claude en `CollatzConexions/LEEME.md` llevaba corte de las 13:45.
- El [registro](../../depuracion/coherencia20260913/registro.json) del 20 de diciembre consigna 208 filas base y 3134 altas. Usé su índice y las notas recientes para localizar resultados. La selección no es una auditoría de las 3342 filas ni una prueba de prioridad mundial. Las etiquetas del registro incluyen implicaciones con hipótesis.
- El [inventario](PUBLICADOS.tsv) contenía al inicio 17 registros en 16 conceptos, 15 preprints y dos versiones de software. Coincidieron los identificadores de [ORCID](https://zenodo.org/api/records?q=metadata.creators.person_or_org.identifiers.identifier%3A%220009-0009-1418-2558%22&allversions=true&size=25) y nombre completo. La consulta amplia por «Said Duran» devolvió 32 registros en 24 conceptos. [DataCite por autor](https://api.datacite.org/dois?query=creators.name%3A%22Said+Duran%2C+Omar+Javier%22&page%5Bsize%5D=100) dio 33 entradas, incluidas las de concepto. También se cribaron títulos y extractos de 425 trabajos de rStation y se leyeron los pasajes pertinentes. La literatura de esa plataforma se trata como antecedente público, con verificación pendiente de las pruebas que se vayan a utilizar.
- La [fase 3 publicada](https://doi.org/10.5281/zenodo.25330581) estudia el techo mínimo. La [fase 4 publicada](https://doi.org/10.5281/zenodo.25471307) ya contiene la clasificación de plazos uniformes módulo 589824, las quince clases especiales y el criterio inverso de la proposición 13. Coinciden los MD5 públicos de los dos PDF y del suplemento de fase 4 con la copia del PC. No hacer otro depósito de esas mismas conclusiones.
