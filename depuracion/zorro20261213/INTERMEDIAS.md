# Gatas y Ratón · Elegir las visitas intermedias de cuatro

14 de diciembre de 2026 · [Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Las primeras fechas](FECHAS_JUNTAS.md) · [El adelanto de cuatro](ADELANTO_CUATRO.md) · [SQLite](VARIACIONES.md)

**Se puede elegir cualquier subconjunto de las fechas candidatas entre la primera y la última visita de cuatro anteriores a la de uno.** Fijados esos dos extremos, todos los patrones se realizan incluso con una misma fecha de uno y una misma fecha de fusión. Si se minimiza el tiempo hasta la fusión, omitir una fecha y volver en la siguiente puede ahorrar **19 o 27 pasos**.

Al [fijar además la primera visita de uno](PATRON_UNO.md) hay patrones imposibles. Para los demás el plazo mínimo después de uno queda entre 4 y 69 pasos.

## Qué se cuenta

T divide por dos en pares positivos y toma (3x+1)/2 en impares, continuando tras 1. Escribimos xⱼ=Tʲn, yⱼ=Tʲ(n+1), pⱼ y qⱼ para los respectivos pesos de entradas impares en [0,j). Se exige xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n en 0≤j≤H con x_H=y_H y p_H=q_H. La primera visita de uno en i es la primera fecha con T(u)=xᵢ para algún 0<u<n. Existe por [la marca de uno](UnaVisita.lean).

Aquí se guarda el conjunto completo E de fechas k<i para las que existe 0<u<n con Tʲu=xₖ, j≤min(k,4). Es una pregunta **en cada fecha exacta**. La pregunta acumulada de los controles anteriores sólo distingue el primer k. El conjunto vacío ocurre cuando hay [empate](RELOJ_CUATRO.md), por ejemplo en i=28 con H=80.

Para E no vacío sean h=min E y b=max E. Se varía n y se minimiza H−b, dejando libre i. La clasificación vale para todos los orígenes con b≤1617915882. Para fechas mayores vale si se pide existencia con n arbitrariamente grande a patrón fijo. Los testigos ocupan clases módulo 2ᴴ en todos sus levantamientos suficientemente altos. Sigue pendiente la necesidad sin límite de fecha para orígenes pequeños.

## La regla completa

Sea S(k)=3ᵖ/2ᵏ con el menor entero p que da un valor mayor que uno. El conjunto finito no vacío E es realizable si y sólo si

* 3/2<S(h)<12393/8192,
* 3/2<S(k)<27/16 para todo k de E.

La primera h posible es 85. **Desde h**, se recorre la lista de candidatos hasta b inclusive. Un candidato tiene 3/2<S(k)<27/16. Se anota 1 si k está en E y 0 si se omite. Ambos extremos son 1. Para h=b hay una sola cifra. Las siguientes fechas se calculan sin logaritmos.

| Fase s del candidato actual | Pasos al siguiente | Factor de s | Aumento del peso |
|---|---:|---:|---:|
| 3/2<s<128/81 | 11 | 2187/2048 | 7 |
| 128/81<s<27/16 | 8 | 243/256 | 5 |

Se mira si en la lista hay un **01** cuyo 1 tiene fase menor que 51/32. Una sola aparición basta, aunque se encuentre muy lejos del final. El mínimo d=H−b es el de la columna correspondiente. Una cifra anterior a h no puede producir el 01.

| Fase S(b) | Sin ese 01 | Con ese 01 |
|---|---:|---:|
| (3/2, α) | 41 | 41 |
| (α, β) | 49 | 49 |
| (β, γ) | 49 | 30 |
| (γ, δ) | 57 | 30 |
| (δ, ε) | 57 | 38 |
| (ε, 27/16) | 38 | 38 |

    α = 146028888064 / 94143178827
    β =     67108864 / 43046721
    γ = 37383395344384 / 22876792454961
    δ =     71303168 / 43046721
    ε =        32768 / 19683

Los extremos son imposibles para las fases por factorización. En particular el punto ε separa dos cierres abiertos. Se usa el de 38 pasos por encima de ε. La cota **57** es óptima como garantía para patrones prescritos. No limita el plazo individual de cada origen.

### Ejemplo con extremos 85 y 134

La lista es 85, 96, 104, 115, 123 y 134. Las cuatro fechas interiores se pueden elegir libremente. El 01 sirve si termina en 104 o 123. Para evitarlo, cada pareja de cifras (96,104) y (115,123) debe ser 00, 10 o 11. Quedan 3²=9 patrones de plazo 57. Los otros siete admiten el plazo 30. Así, las 16 elecciones caben con H=191 y primera visita de uno en 150. Las siete más rápidas caben además con H=164 e i=160.

## La inversa y el calendario

Antes de i faltan también las visitas de hasta tres pasos por [PrimerasVisitas.lean](PrimerasVisitas.lean). No hay visitas hasta 21. Sea x=xₖ y w=xₖ₋₁. En una visita puntual, las tres imágenes intermedias de u son al menos n. La tercera es distinta de w porque una coincidencia habría dado una visita de tres en k−1. Las dos primeras entradas de u deben ser impares. Al comprobar las dos restantes, 1100 baja del suelo y 1110 exigiría que la inversa par coincidiera con w. La ruta 1111 exigiría w≡79 módulo 81, ausente en las [filas anteriores a la marca de uno](UnaDatos.lean).

Sólo queda 1101. Da **27u+23=16x**, 3n<2x y 16x<27n. Además x≡20 módulo 27, con restos posibles 20, 47 y 74 módulo 81. El último exigiría w=2x≡67, donde las filas dan 500w≤898n. El recíproco se comprueba con x=27a+20 y u=16a+11. [VisitaIntermedia.lean](VisitaIntermedia.lean) prueba la caracterización por alturas enteras y la unicidad del origen visitante sin tope adicional de fecha.

En la banda física se puede decidir directamente con Wₖ=3^(pₖ)/2ᵏ. Para 72<k≤1617915882 y antes de uno, hay visita si y sólo si xₖ mod 81 está en {20,47} y 3/2<Wₖ<27/16. [UmbralIntermedio.lean](UmbralIntermedio.lean) aplica la separación ya disponible a los exponentes pₖ−3 y k−4, junto con el resto de 72 cifras. En los descartes se usa [VentanaFisica.lean](VentanaFisica.lean) con fecha b hasta min(H,b+150). Para orígenes arbitrariamente grandes basta fijar la palabra hasta la fecha examinada y pasar a pendientes. Las desigualdades límite con 1, 3/2 y 27/16 son estrictas por factorización a estas alturas.

La primera visita estricta satisface la [banda inicial](RELOJ_CUATRO.md#el-adelanto-estricto). Para dos candidatos consecutivos la razón entre fases tiene que estar en (8/9,9/8). Hasta once pasos las únicas parejas de longitud y peso posibles son (8,5) y (11,7). Sus intervalos de partida se separan en 128/81. [OchoOnce.lean](OchoOnce.lean) verifica la cuenta y el retorno. La fase al llegar por once pasos es mayor que 6561/4096>51/32. Por tanto, el 01 que permite el cambio siempre acaba en un salto de ocho.

## Construcción de cualquier patrón

Se guarda la terna (z,c,t) con z=1+pⱼ−qⱼ, c=yⱼ−3xⱼ cuando z=0 y c=3^(z−1)yⱼ−xⱼ cuando z≥1, t=xⱼ mod 81. En cada fecha candidata la fase normalizada es s=S(k). En dos de las ternas la pendiente real de la palabra es 3s. Las letras de esta tabla designan estados locales, independientemente de las columnas A/B/C/D.

| Estado | Índice del control | Terna | Wₖ | Visita de cuatro |
|---|---:|---|---|---|
| M | 0 | (0,11,47) | s | sí |
| A | 1 | (1,3,10) | s | no |
| B | 2 | (1,9,71) | 3s | no |
| V | 3 | (1,2,20) | s | sí |
| W | 4 | (1,2,47) | s<51/32 | sí |
| C | 5 | (0,8,76) | s | no |
| R | 6 | (2,4,26) | 3s | no |

Se entra en M en h por la construcción del primer adelanto. Las [29 palabras de transición](RutasIntermedias.lean) dan las siguientes posibilidades, según se quiera ocupar u omitir la fecha siguiente.

1. Sin cambiar de familia, cada fecha elegida admite M. Cada omitida permite escoger entre A, B y C. Desde M o B se llega a cualquiera de A, B y C. Para volver a M desde una omitida se elige A si el salto mide ocho y B si mide once. M también vuelve a M en ambos saltos.
2. Para aprovechar el primer 01 admisible se elige C en la omitida y W en la elegida. C→W usa 11011100. Se necesita fase de entrada menor que 136/81, equivalente a fase de salida menor que 51/32.
3. Desde W, V o R se llega a V si la próxima fecha está elegida y a R si se omite. La opción más corta sigue disponible después de cualquier continuación.

[PatronesCuatro.lean](PatronesCuatro.lean) prueba por inducción que estas opciones se encadenan para cualquier lista finita de elecciones y saltos. Se termina en M si se usa la primera construcción. La segunda acaba en V o W. Cuatro colas desde M y cuatro desde V dan los plazos de la tabla. Las de V sirven también desde W porque empiezan por 1 y esa entrada hace coincidir los restos módulo 81. En las colas de M de 38, 41, 49 y 57 pasos, uno llega a los 15, 18, 16 y 16 pasos respectivamente. En las colas de V llega cuatro pasos antes de H.

### Cómo se comprueban las palabras

Para cada entrada izquierda a de las palabras se determina la derecha como (a+c) mod 2 y se aplica la [transición de franjas](Encierro.lean). El resto pasa a 41(3ᵃt+a) mod 81 y W se multiplica por 3ᵃ/2. Se exige W>1 y W<17/2, o W<17/6 con z=0. El coeficiente c queda positivo antes del final y se alcanza z=1, c=0. Una fusión anterior con pesos distintos mantendría esa diferencia hasta H.

Para descartar toda visitante de cuatro se examinan todas las inversas de hasta cuatro pasos. Si una tiene j entradas y peso p se exige W>3ᵖ/2ʲ. Basta comprobar la desigualdad débil en el extremo inferior de la banda abierta. En las fechas elegidas se exige el resto 20 módulo 27, con 3/2<W<27/16. En el sitio de uno, resto 2 módulo tres y W<3/2. Los controles recorren cada prefijo, incluso los situados entre dos candidatos. Los márgenes estrictos dan las decisiones físicas en los levantamientos suficientemente altos. El prefijo hasta h ya tiene la garantía de la construcción inicial.

Esto prueba que todos los patrones caben a los plazos anunciados. La necesidad del plazo requiere descartar las demás rutas, incluidas las que salen de estas siete ternas.

## Por qué no se puede fusionar antes

El [control exacto](control_intermedias.py) trabaja con fracciones. Al permitir que dos intervalos contiguos se unan por su extremo común sólo se amplía el conjunto usado para descartar. Para las construcciones se verifican los intervalos abiertos originales.

**Primera llegada a V o W.** Se parte de M con todo (3/2,27/16), incluso la parte que no corresponde a una primera visita. Se conservan las 190 ternas anteriores a la marca de uno. Para cada bit se transporta el intervalo de W y se intersecta con el suelo y los techos. Ante resto 2 módulo tres se exige W>3/2 mientras no llegue uno. Si la nueva terna es V o W, se registra la parte con W<27/16 como llegada y se permite continuar sólo por encima de ese umbral. Todos los demás estados se conservan, incluidas las visitas de cuatro de otras firmas.

La unión con las capas anteriores se estabiliza al comparar por vez 47 y queda cerrada con 132 ternas. La única primera llegada es W con fase en (3/2,51/32). Se extraen todas las visitas posibles antes del cambio dentro de ese cierre y se avanza desde ellas ocho y once pasos, admitiendo incluso cambios intermedios. En ninguna de esas dos capas hay llegada a V o W. Por tanto, cuando se entra por primera vez en W, el candidato inmediatamente anterior se tuvo que omitir. Eso exige el 01 indicado. El cierre acumulado ya admite toda longitud anterior.

**Última visita b.** Dieciséis pasos antes de b se permiten todas las ternas previas con cualquier altura admisible. Es lícito porque b≥85 y la marca de uno no puede haber ocurrido antes de b. Tras dieciséis avances, las condiciones de visita dejan nueve ternas. Hacia atrás se parte de la marca obligada (0,2,59) con 1<W<532/500, que debe ocurrir después de b y a más tardar en H−4. Se usa el [retroceso del reloj](control_reloj_cuatro.py) olvidando el resto ternario. En cada capa se vuelve a admitir la marca para permitir todos los plazos menores.

Para cada uno de los 54 presupuestos de 4 a 57, la intersección de ambos cálculos sólo admite M, V y W. Para cada una da exactamente las bandas cubiertas por las colas de longitud a lo sumo ese presupuesto, descontando el extremo imposible ε. Para menos de cuatro pasos ya lo impide la marca. De este modo, si falta el 01, se exige el plazo de M. Si aparece, el plazo de V o W es menor o igual al de M y se alcanza por la segunda construcción. El descarte permite más posibilidades que el problema original, pues tras b no impone la prohibición de otra visita de cuatro. Las palabras que alcanzan los mínimos sí la cumplen hasta i exclusivo.

## Cuánta información se puede guardar

Si b>h, el número r de saltos entre candidatos es exactamente

    r = 2(b−h) − 3(p_b−pₕ).

En efecto, cada uno de los dos saltos aporta una unidad a ese lado derecho. Hay m=r−1 fechas interiores y **2ᵐ patrones**. Con el cierre de M se pueden elegir 2ᵐ palabras distintas con los mismos h,b,i,H. Sus prefijos de b paridades son distintos porque a esa altura ya deciden todas las visitas mediante pendientes y restos. Si b=h sólo hay un patrón.

Como la razón de las fases finales e iniciales está acotada por 9/8 y por 8/9, m/(b−h) tiende a 2−3 log(2)/log(3). En particular las ventanas de paridades que pueden ocurrir antes de uno contienen al menos 2ᵐ palabras distintas de longitud b−h, aun fijando la entrada en h. Esto limita lo que puede ahorrar un recuento que distinga todas las palabras en [la transferencia al representante](CUPO_RESTO.md). No decide cuántas de ellas podrían pertenecer a un origen con fallo de transferencia.

Con un voto por patrón, la proporción que no tiene el 01 admisible es a lo sumo (3/4)^⌊m/4⌋. De tres candidatos seguidos al menos uno tiene fase menor que 51/32. Si los dos primeros están por encima, ambos saltos son de ocho y (27/16)(243/256)²<51/32. En cada bloque disjunto de cuatro cifras interiores, una de las tres últimas admite el 01 con su anterior. Prohibirlo quita al menos una de cada cuatro elecciones en ese bloque. El cálculo se refiere a patrones equiponderados. Los orígenes que realizan un patrón pueden tener multiplicidades diferentes.

## Tablas A/B/C/D de Fase 3

Se conserva la misma población al mover el corte. A y B cuentan la fórmula en el corte inicial y el nuevo. C y D cuentan la unión con la copa en esos cortes. Las últimas columnas son N−C y N−D. Se muestran filas seleccionadas de los [202 puntos](intermedias_20261214.jsonl) guardados en `fase3variaciones`. La vista `fase3abcd` conserva los 178 cruces no iniciales.

### Repeticiones observadas

En `abc_vueltas_cuatro` se seleccionan en `fase3ramas` los prefijos con cuatro anterior a uno. Todos tienen h=85. Un voto por prefijo, en orden numérico de resto desde cero dentro de cada H. Se empieza en cero pasos después de h. La fórmula busca otra visita con la firma M, la copa busca otra con firma diferente. Sólo se cuentan visitas anteriores a i.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|126|49|51|0|0|0|0|51|51|
|145|11|1836|0|255|0|255|1836|1581|
|145|19|1836|0|306|0|714|1836|1122|
|145|30|1836|0|306|0|714|1836|1122|
|164|11|35904|0|6783|0|6783|35904|29121|
|164|19|35904|0|8619|0|20502|35904|15402|
|164|30|35904|0|10659|0|22287|35904|13617|
|164|38|35904|0|11424|0|25296|35904|10608|
|164|49|35904|0|11424|0|25296|35904|10608|

En H=164 los 10608 que quedan no repiten antes de uno. Los otros 25296 se distribuyen en 17034, 6630, 1479 y 153 con dos, tres, cuatro y cinco visitas totales. Al ponderar por la columna `cantidad`, los mismos prefijos con repetición representan 66198 de las 381786 clases completas. Un recuento por prefijo y otro por clase dan proporciones distintas.

En [tramos del calendario](FRECUENCIA_CUATRO.md#tramos-en-los-patrones-ya-conocidos) se reutilizan las máscaras de 85 a 134, 180 y 218 para medir la frecuencia local de las visitas.

### Plazo por patrón

En `abc_patrones_cuatro` se fija h=85. El índice es b y el corte es el presupuesto de H−b, empezando en 29. Cada máscara de las m fechas interiores tiene un voto, la más temprana en el bit bajo. La fórmula usa el cierre de M y la copa permite el de V o W cuando está habilitado. El cierre común sigue disponible si ya se tiene el corto.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|96|30|1|0|0|0|0|1|1|
|96|49|1|0|1|0|1|1|0|
|115|30|4|0|0|0|1|4|3|
|115|49|4|0|4|0|4|4|0|
|123|41|8|0|8|0|8|8|0|
|134|30|16|0|0|0|7|16|9|
|134|56|16|0|0|0|7|16|9|
|134|57|16|0|16|0|16|16|0|
|142|30|32|0|0|0|23|32|9|
|142|49|32|0|32|0|32|32|0|
|153|38|64|0|64|0|64|64|0|
|161|30|128|0|0|0|101|128|27|
|180|30|512|0|0|0|404|512|108|
|199|30|2048|0|0|0|1724|2048|324|
|218|30|8192|0|0|0|7220|8192|972|
|218|56|8192|0|0|0|7220|8192|972|
|218|57|8192|0|8192|0|8192|8192|0|

En b=218 las trece elecciones interiores producen 8192 preguntas. La fórmula sola no cubre ninguna a 56 pasos. La ampliación deja 972 sin cubrir desde 30 hasta 56. Al dar un paso más se cubren todas.

### Desde qué extremo se detecta el ahorro

En `abc_memoria_cuatro` se eligen los b con plazos diferentes y al menos dos cifras interiores. Se mantienen todas las máscaras. Hay m enlaces posibles desde la primera cifra interior hasta b. El corte t empieza en cero. La fórmula busca el 01 admisible en los primeros t enlaces y la copa en los últimos t, permitiendo que se solapen.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|134|1|16|0|4|0|4|16|12|
|134|2|16|0|4|0|7|16|9|
|134|4|16|0|7|0|7|16|9|
|142|1|32|0|8|0|20|32|12|
|142|2|32|0|8|0|20|32|12|
|142|4|32|0|14|0|23|32|9|
|161|2|128|0|32|0|80|128|48|
|161|4|128|0|56|0|101|128|27|
|161|6|128|0|74|0|101|128|27|
|199|3|2048|0|896|0|1184|2048|864|
|199|6|2048|0|1184|0|1724|2048|324|
|199|10|2048|0|1724|0|1724|2048|324|
|218|1|8192|0|2048|0|2048|8192|6144|
|218|2|8192|0|2048|0|3584|8192|4608|
|218|3|8192|0|3584|0|4736|8192|3456|
|218|4|8192|0|3584|0|5600|8192|2592|
|218|6|8192|0|4736|0|6734|8192|1458|
|218|8|8192|0|6464|0|7220|8192|972|
|218|10|8192|0|6896|0|7220|8192|972|
|218|12|8192|0|7220|0|7220|8192|972|
|218|13|8192|0|7220|0|7220|8192|972|

En b=218, inspeccionar ocho enlaces desde cada lado ya detecta los 7220 patrones que admiten el plazo corto. Si sólo se leen los primeros ocho se detectan 6464. Los 972 restantes tras el examen completo exigen 57.

## Reproducción y alcance

Desde esta carpeta ejecutar `python3 -B control_intermedias.py --salida intermedias_20261214.jsonl`. Las consultas a [afirmaciones.db](../../afirmaciones.db) son de sólo lectura. El [generador](../../guardarafirmaciones.py) recoge el lote desde [series.json](series.json). La [salida del control](evidencia_intermedias.txt) incluye las comprobaciones siguientes.

* Se reconstruyeron 800 órbitas enteras con n igual al representante de la palabra más 2ᴴ. Se probaron todas las inversas hasta cuatro pasos, las dos trayectorias, el marco y la primera fusión.
* Se contrastaron los patrones de `fase3ramas` en H=126,145,164 y se propagaron conjuntos de máscaras por `fase3arbol` en H=172,191,210,229,248,256. Cada patrón observado cumple el mínimo. En los presupuestos registrados que coinciden con el mínimo o el plazo común, se comprobó que está presente.
* Con la base regenerada, `python3 -B verificar_intermedias.py` ejecuta un [segundo control](verificar_intermedias.py). Calcula los hijos con representantes enteros de cada estado, usa las ganancias de las inversas y sigue las paridades hasta la fusión o H=275. Determina el mínimo de cada uno de los 16383 patrones sin usar la regla del 01. También coteja los 493484 votos con SQLite.
* Lean 4.32.2 verificó la inversa, el umbral físico, los saltos, las 29 transiciones, las ocho colas y el encadenamiento abstracto. Se revisó `#print axioms` sin `sorryAx`. La unión entre las palabras y los levantamientos físicos, el cierre de 132 ternas y el descarte de plazos se justifican por escrito y con cálculo exacto. El resultado completo no está formalizado.

Queda por fijar también i. La libertad de las fechas interiores con i elegido por la construcción no asegura la misma libertad cuando se prescribe i por adelantado.
