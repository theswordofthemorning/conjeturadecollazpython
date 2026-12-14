# Gatas, Leonas y Cabras · El coste de permitir divisiones compartidas

[Cajas](CAJAS.md) · [Último 00](COLAS.md) · [Programa](control_coste.py) · [Evidencia](evidencia_coste.txt) · [Tablero](coste_20261213.jsonl)

**Con dos divisiones compartidas, la caja mínima pasa de (2,17) a (3,53) al exigir que el impar no baje en toda la clase. Con una sola división, la caja mínima se mantiene en (3,89).** En cada mínimo de la columna exigente se puede retrasar la primera fusión sin aumentar el presupuesto ni exceder 2048 veces el origen. Son pruebas escritas con certificados finitos en enteros y fracciones. Estas nuevas afirmaciones quedan fuera de Lean.

La continuación en [distancia siete](SIETE.md) clasifica los prefijos de las cajas (2,20) y (2,29) con presupuestos seis y cuatro. De allí se deducen [cotas de altura sin imponer caja](ALTURA_VECINAS.md).

## Qué se varía

Desde (n,n+1) con **n impar positivo** usar T, pesos p,q y coordenadas k,c de [Cajas](CAJAS.md), con k≤K y |c|≤C en todo prefijo. Se exige primera fusión de pesos iguales en tiempo H, sin retorno equilibrado anterior. D limita el número de pasos 00 de entrada simultánea par. F exige 3ᵖ≥2ⁱ en cada instante i hasta H, equivalente a Tⁱ(n)≥n en la **clase completa** módulo 2ᴴ por transporte afín. Para un representante aislado interviene además el término aditivo.

Cada entrada indica las cotas necesarias y suficientes por coordenada. Cuando D≥6 se admite también D infinito. La fila D=0 ya tiene tres alternativas en [Cajas](CAJAS.md).

| A lo sumo D pasos 00 | Sin exigir F | Exigiendo F |
|---:|---|---|
| 1 | (3,89) | (3,89) |
| 2 | (2,17) | (3,53) |
| 3 | (2,13) | (2,35) |
| 4 o 5 | (2,13) | (2,29) |
| ≥6 | (2,13) | (2,20) |

Los siguientes pares (h,r) significan n=r+2ʰt para t≥0 entero. El control directo recorre ambas trayectorias y comprueba las cotas, la primera llegada y la cuenta de 00. La constancia de paridades, pesos, k y c para todo t se deduce de que los incrementos en tiempo i son 2^(h−i)3ᵖt y 2^(h−i)3ᑫt.

| 00 usados | h | r | (K,C) | Primera pérdida de F |
|---:|---:|---:|---|---:|
| 1 | 27 | 27836411 | (3,89) | 21 |
| 2 | 18 | 9979 | (2,17) | 12 |
| 3 | 17 | 61179 | (2,13) | 13 |
| 1 | 51 | 1686862298660859 | (3,89) | — |
| 2 | 54 | 7757714368744187 | (3,53) | — |
| 3 | 61 | 1481179230610377467 | (2,35) | — |
| 4 | 53 | 6048781308935163 | (2,29) | — |
| 6 | 61 | 1957637460349311995 | (2,20) | — |

El [lote de SQLite](VARIACIONES.md) toma estas ocho recetas con igual peso, cada una hasta min(h,plazo). F mide el control inferior y la copa mide sólo |c|≤C. A plazo 61 y C=17 caben dos recetas, ninguna conserva F. Al pasar a C=20 entra por primera vez una que sí la conserva. El conteo entre ocho recetas ilustra la prueba de mínimos, que requiere también excluir cualquier otra receta.

## Prueba de necesidad

El primer paso lleva a (1,−1) con el izquierdo en el lado de mayor peso y pendiente 3/2. A continuación hay retorno o se llega a (2,−1). Así K≥2. Al permitir origen par aparece la familia corta de [Reinicios](REINICIOS.md), de ahí la condición sobre n.

1. Desde (0,0,0) cerrar hacia atrás los estados (k,c,d), donde d son los pasos 00 todavía necesarios. Los padres sin 00 conservan d. El padre de división simultánea tiene (k,2c,d+1) si d<D. Con D libre se olvida el contador. Se elimina k>0 con 3∣c, se respetan las cotas y se excluyen como padres los estados equilibrados de distancia 0 o 1. El tiempo inicial se trata aparte. Todos los estados desde tiempo 1 de una trayectoria admisible quedan incluidos por inducción desde el final.
2. En las primeras cuatro exclusiones de la tabla inferior, la clausura ni siquiera contiene (1,−1,d). Para las restantes se añade una etiqueta que indica si el izquierdo tiene mayor peso, o mayor sitio cuando hay empate. Las dos paridades posibles del sitio inferior determinan los hijos, la etiqueta y el factor de pendiente izquierdo f, igual a 1/2 o 3/2. En efecto, aumentar en dos el sitio de menor peso añade 2·3ᵏ al otro y preserva el nuevo estado. En un empate de pesos a la salida la diferencia con signo es constante.
3. En cada estado inicial admisible poner B=3/2. Propagar los valores Bf≥1 por máximos dentro del conjunto inverso. El programa verifica al final para toda transición pertinente que si Bf≥1 el hijo está etiquetado con una cota al menos Bf. Así por inducción cada prefijo que cumple F tiene pendiente ≤B en su estado. El destino no tiene etiqueta. Basta esta comprobación del resultado, independientemente del orden o del número de rondas de propagación.

| K | C | D | Se usa F | Estados inversos | Etiquetas alcanzadas |
|---:|---:|---:|---|---:|---:|
| 2 | ∞ | 1 | no | 6 | 0 |
| ∞ | 88 | 1 | no | 41 | 0 |
| ∞ | 16 | 2 | no | 11 | 0 |
| ∞ | 12 | ∞ | no | 14 | 0 |
| 2 | ∞ | 2 | sí | 57 | 15 |
| ∞ | 52 | 2 | sí | 137 | 17 |
| ∞ | 34 | 3 | sí | 260 | 63 |
| ∞ | 28 | 5 | sí | 557 | 161 |
| ∞ | 19 | ∞ | sí | 117 | 36 |

La clausura no impone plazo. En los casos con C finito se comprueba también hacia delante usando pares de sitios, pues disminuir k≥2 exige 3^(k−1)≤3C y para llegar a cero hay que pasar por cada nivel. El guion de cálculo representa una cota de caja infinita con cero. Los testigos y la monotonía en K,C,D completan la prueba.

## Alargar las cinco clases con F

Después del paso j indicado se pueden insertar dos bucles distintos en cada trayectoria. En el punto de inserción k=1, el izquierdo tiene menor peso y el par está determinado por su sitio v y c. La posición se cuenta desde el origen. Las cadenas son paridades **del izquierdo** en orden temporal. La evidencia da las cadenas completas.

| 00 | j | c | Bucle de subida | Bucle de bajada |
|---:|---:|---:|---|---|
| 1 | 9 | 14 | 110111010011 | 1101110110001111110011110011100110011110010 |
| 2 | 18 | 23 | 011 | 11101010 |
| 3 | 18 | 23 | 011 | 11101010 |
| 4 | 17 | 11 | 101 | 11011100 |
| 6 | 28 | 11 | 101 | 11011100 |

Cada bucle vuelve al mismo estado orientado, sin 00 ni igualdad ni retorno y dentro de la misma caja. Se verifica insertándolo una vez y reconstruyendo la clase bit a bit. Al repetir, basta imponer el bit izquierdo indicado, que determina el siguiente bit libre de n por coeficiente impar. El estado orientado determina la otra paridad. Al volver, ambos pesos han aumentado por igual. Las dos pendientes se multiplican por el mismo factor, 3 elevado al número de unos de la cadena dividido por dos elevado a su longitud.

Sea α el multiplicador de subida y β el de bajada. Se comprueba 9/8≤α<2 y 1/2<β<1. Para insertar b bucles partir de P=1 y multiplicar por α si P<2 o por β en otro caso. Así 1≤P<4. Los prefijos de los bucles insertados una vez tienen pendiente izquierda ≥1 en subida y ≥3/4 en bajada. La bajada sólo se usa con P≥2. Las pendientes derechas son ≥1/4 y las de ambos lados <84 en las piezas antes de escalar. También se comprueban esas bandas y F en el ejemplo de partida. Por ello con cualquier b se conserva F, toda pendiente está entre 1/4 y 336 y H≤61+43b. H crece sin límite al variar b.

## La duración de esta receta es logarítmica

Tras como máximo seis bucles se alcanza [2β,2α), porque α⁶≥2. Desde entonces la coordenada logarítmica de P/(2β) en base α/β avanza por rotación con incremento log en esa base de α. La decisión es el cruce del entero al sumar el incremento. En d letras hay a lo sumo d+1 palabras posibles por las d partes enteras, como en [Empalmes](EMPALMES.md).

Cada inicio de bucle tiene sitio izquierdo v distinto, pues repetirlo repetiría el par y adelantaría la primera igualdad. Además v≤336(n+1+4H/3) por la [identidad telescópica](VIGENTES.md#de-las-pendientes-a-la-altura-real). Para d=⌈log₂(336(n+1+4H/3))/3⌉, una palabra de d bucles fija al menos 3d bits de v y lo determina del todo al ser positivo. Contando hasta seis inicios transitorios y hasta d−1 sin continuación suficiente se obtiene

    b ≤ 6+2d,     H ≤ 405+29 log₂(336(n+1+4H/3)).

Los primeros j bits fuerzan n≥507. Si H≥2n, entonces H≥1014 y H≤405+29 log₂(672H), imposible desde 1014 porque el lado derecho ya es menor y crece más despacio. Así H<2n y por sustitución **H=O(log n)**. Ambos sitios son menores que 2048n. Sólo se ha acotado la receta de inserción. El problema de clasificar todos los prefijos admisibles sigue abierto.

    python3 -B control_coste.py --bucles 32

Además de los certificados, se ensayan 32 inserciones por fila con el menor representante y su primer levantamiento. La duración logarítmica usa la elección determinista entre los dos bucles.
