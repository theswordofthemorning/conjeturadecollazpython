# Ratón y Leonas · Cuántas reuniones tendrían que fallar a la vez

15 de diciembre de 2026 · [La clase 11](BANDA_ONCE.md) · [Lema del círculo](ARCOS.md) · [Comprobaciones](evidencia_multiplicidad.txt)

**Si un solo entero positivo no llega a 1, el número de fallos distintos en cada banda suficientemente alta crece al menos como una potencia de su inicio dividida por un logaritmo.** Antes se exigía al menos un fallo por banda. La potencia en todas las bandas usa una cota externa de formas lineales. Para una sucesión ilimitada de bandas obtenemos una potencia por un argumento elemental.

## Qué se cuenta

T divide por dos los pares y envía los impares a (3n+1)/2. Se sigue después del 1. Escribir u∼v si dos iterados de T coinciden, con relojes independientes y sin tope. Para índices positivos, g(a) es la clase de 2a−1 bajo ∼. Llamar H(a) a g(a)=g(2a) y D(a) a g(a)=g(a+1). Un fallo significa que **jamás** se da el encuentro. No basta con agotar un plazo.

Para Y entero positivo poner X=36Y y L=1+⌊log₃(4X)⌋. Las cuentas son de índices diferentes, con extremos incluidos.

| Cuenta | Qué falla | Dónde |
|---|---|---|
| B(Y) | H(q) | Y≤q≤18 874 368Y, q≡11 módulo 12 |
| E | H(a) | 4Y≤a≤1536Y |
| D | D(a) | X≤a≤4X |

Por [la identidad de la clase](CONSULTAS_NUEVE.md), cada q=12k+11 de B(Y) cuenta exactamente un x=9k+8 que no se reúne con 9x+2. D sin argumento es un cardinal.

**Teorema finito.** Si el impar positivo y, no divisible por 3, no llega a 1, para todo entero Q≥2 que cumpla

    X ≥ 2²⁸ y Q⁷,     ‖i log₂(3/2)‖ > 8Q/X     para 1 ≤ i < Q,

se tiene

    Q−1 ≤ 120(1+648L) B(Y).

Aquí ‖·‖ es distancia al entero más próximo. De cualquier contraejemplo se obtiene tal y quitando doses, haciendo un paso impar y quitando de nuevo los doses. La prueba vale tanto para un ciclo ajeno a 1 como para una órbita sin repeticiones.

## 1. Cuánto se puede reutilizar un fallo

Las [35 rutas de la banda](banda_once_20261215.txt) prueban H(a) con preguntas H(q) de la clase especial, a/4≤q≤12288a. Hay 120 posiciones de consulta entre todas las rutas. En cada posición q es afín de pendiente positiva en el parámetro que determina a. Fijar q y la posición deja a lo sumo un a. Luego E≤120B(Y).

En las [primeras doce rutas de Ratón](../raton20261212/evidencia_banda_doce.txt), cada D(z) con 3∤z, X≤z≤192Y, se deduce usando sólo H(p) del intervalo de E. En efecto z=18v+r, 1≤r≤17 y v≥1. Cada p satisface z/9≤p≤8z por comparación en v=1 y en las pendientes. Las 43 posiciones de consulta tienen pendiente positiva. Entre estos z hay a lo sumo 43E fallos. En ambas tablas se usa g(2a)=g(3a), así que comparar a con 3a también cuesta una H(a).

Para D(a) fallida en [X,4X] seguir los pasos de [CambiosBanda](CambiosBanda.lean). Usamos las [identidades de Ratón](../raton20261212/Banda.lean).

- Si 3∤a ya tenemos una salida z=a. En otro caso escribir a=3u.
- Si a≤3X o si 3∤u, o bien falla H(2u) o bien falla D(4u), por g(3u)=g(2u) y g(4u+1)=g(3u+1). En el segundo caso continuar en 4u si a≤3X. Si a>3X, terminar en z=4u, que no es múltiplo de 3.
- Queda a>3X con 3∣u. Si falla D en 2u+1, 3u+1 o 3u+2, terminar en uno de esos z. En otro caso debe fallar D(2u), por g(2u+2)=g(3u+3) y g(2u)=g(3u). Continuar en 2u.

Cada continuación permanece en [X,4X] y quita un factor 3. Toda salida z está entre X y 192Y y es coprima con 3. Si b es el último índice antes de salir, desde el a inicial se tiene 3ⁱb=2ʲa con 3ⁱ≤4X. Hay L posibilidades para i. Fijados b e i, hay a lo sumo tres valores de j, pues los posibles a están en una razón de 4 a 1. El resto de j módulo 3 los distingue.

Un H(p) fallido determina a lo sumo un b por 3p=2b. Un z determina a lo sumo cinco b por las relaciones z=b, 3z=4b, 3z=2b+3, z=b+1 o z=b+2. Así, por [recuperación del origen](CargoBanda.lean),

    D ≤ 3L(E+5·43E) = 648LE.

## 2. Dos colores abundantes en la misma escala

Colorear el índice a según 2a−1 llegue o no a 1. Igual identidad implica igual color. Para obtener ambos colores partir de 1 y de y.

Para un impar positivo z coprimo con 3, tomar los dos exponentes k de 1 a 6 tales que 2ᵏz valga 4 o 7 módulo 9. Las dos antepasadas u=(2ᵏz−1)/3 son impares positivas coprimas con 3 y tienen a z como siguiente impar. En orden de tamaño satisfacen 3u≤16z y 3u≤64z respectivamente. Se comprueba en los seis restos posibles. Por unicidad del siguiente impar, las 2ⁿ palabras de longitud n dan valores distintos a profundidad fija, incluso si hay un ciclo.

Emparejar cada palabra con su complemento bit a bit. En cada nivel el producto de los dos tamaños crece a lo sumo por un factor 16·64/9<128. A profundidad d+1 el producto es a lo sumo 128^(d+1)y² para cualquiera de las dos raíces. Tomar d mínimo con 2ᵈ≥64Q². Como 2^(d+1)<256Q², ese producto es a lo sumo X². Se conserva un valor z≤X de cada una de las 2ᵈ parejas.

Para cada z tomar otra antepasada impar u, empezando en k=1 o 2 según z módulo 3 y aumentando k de dos en dos hasta u≥2X−1. Como cada aumento cambia u en 4u+1, se tiene u<8X−1. Los índices (u+1)/2 son distintos por unicidad del siguiente impar. Hay al menos 64Q² de cada color en [X,4X). Véanse [SemillasBanda](SemillasBanda.lean) y [ArbolBanda](ArbolBanda.lean).

## 3. El giro que impide tener pocas separaciones

Suponer D+E+1<Q. Llevar [X,4X) a [X,2X) dejando fija la primera mitad de escala y enviando a≥2X a ⌊a/2⌋. Hay a lo sumo tres orígenes por índice. Al pasar de 2b o 2b+1 a b se puede cambiar de color a lo sumo D+2E veces en total, comparando primero con 2b y luego con b. Cada color conserva al menos M índices, donde M es el menor de los dos recuentos en [X,2X) y 3M+D+2E≥64Q².

En el círculo de coordenada log₂(x/X) para X≤x<2X, dar a x el color de a=⌊x⌋. Cada celda mide entre 1/(2X) y 2/X vueltas, por la derivada del logaritmo. La masa minoritaria m es al menos M/(2X). Hay 2r≤D+1 cambios, contando el posible cambio en el corte X.

Girar en α=log₂(3/2) equivale a multiplicar x por 3/2 y dividir el resultado por dos si alcanza 2X. Llamar b a la parte entera de la imagen y c=⌊x/2⌋. Entonces a vale 2c o 2c+1. Antes del corte de la imagen se tiene 3c≤b≤3c+2. Tras el corte se tiene 3c−1≤2b≤3c+2. Por g(2c)=g(3c), la diferencia de colores requiere al menos un fallo entre

    D(2c), D(3c−1), D(3c), D(3c+1), H(b).

Todos están en las franjas contadas. Una D fallida afecta a lo sumo dos c, uno por 2c y otro por los tríos disjuntos, y por tanto a lo sumo cuatro celdas de partida. Cada b pertenece a una sola rama del giro porque 3X/2 es entero. Su celda tiene preimagen en x de longitud a lo sumo 4/3 y toca como máximo tres celdas de partida. La longitud de desacuerdo ε entre el color y su trasladado cumple

    ε ≤ (8D+6E)/X < 8Q/X,      rε < M/(2X) ≤ m.

La segunda desigualdad usa 2r≤D+1 y 3M+D+2E≥64Q². Por el [lema de los arcos](ARCOS.md) existe 1≤i≤r<Q con ‖iα‖≤ε. Contradice la separación exigida. Así Q≤D+E+1, que con las cargas del apartado 1 da la cota anunciada.

## 4. Qué bastaría para cerrar la copa

**Sin resultados externos.** α es irracional por factorización única. Hay infinitos récords estrictos Q de ‖Qα‖ por el principio del palomar aplicado a los múltiplos de α módulo 1. Sea s<Q un índice del mínimo anterior y p, q los enteros más cercanos a sα y Qα respectivamente. El determinante Qp−sq es no nulo, pues si ambas fracciones coincidieran el error de Q sería mayor. Por tanto

    1 ≤ |Qp−sq| ≤ Q‖sα‖+s‖Qα‖ < 2Q‖sα‖.

Tomar Y=⌈2²⁸yQ⁷/36⌉. Se cumplen ambas condiciones del teorema. De fallar Collatz habría c(y)>0 y una sucesión ilimitada de Y con B(Y)≥c(y)Y^(1/7)/ln Y. **Bastaría probar B(Y)=o(Y^(1/7)/ln Y)** al tender Y a infinito.

**En cada banda alta.** Para i≥1 se tiene ‖iα‖>1/(484 i^13,3) por la forma de Simons y de Weger que recoge [Lagarias, prueba del lema 2.2, p. 571](https://deepblue.lib.umich.edu/bitstream/handle/2027.42/135390/jlms0562.pdf?sequence=1#page=10). Se divide la forma lineal en logaritmos por ln 2<1. Así basta tomar Q=⌊(X/(2²⁸y))^(10/143)⌋ cuando sea al menos 2. Se obtiene B(Y)≥c(y)Y^(10/143)/ln Y para todo Y suficientemente grande si hay un contraejemplo.

La versión asintótica de [Rhin, p. 160, ecuación (8)](https://doi.org/10.1007/978-1-4757-4267-1_11), [cotejada en el laboratorio](../cst20260930/revision_rozier_20261016/REVISION.md), da aún más. Para el entero p más próximo a iα, la altura de (i+p)ln 2−i ln 3 es a lo sumo 2i. Para i grande la distancia es al menos (2i)^(−7,616). Los finitos i restantes tienen distancia positiva. Por tanto para Q suficientemente grande el mínimo hasta Q es al menos (2Q)^(−7,616). Con Q=⌊(X/(2²⁸y))^(125/1077)⌋ se cumplen ambas condiciones, pues 1+7,616=1077/125. El umbral asintótico queda sin cuantificar.

En consecuencia **Collatz equivale a que el límite inferior de B(Y)·ln Y / Y^(125/1077) sea cero**. Un sentido usa la cota externa, el otro que bajo Collatz B(Y)=0. Ahora bastaría dejar pocos fallos en una sucesión de bandas, aun sin determinar dónde están. La densidad cero por sí sola permite cantidades mayores. Falta una cota superior de esa fuerza. Tampoco se ha demostrado que ninguna de las 6800 familias pendientes esté completa mediante este argumento.

## Alcance de la verificación

Prueba escrita del encadenamiento, los recuentos, el círculo y los corolarios. Lean 4.32.2 verifica las ramas, el emparejamiento complementario, el traslado de una diferencia, la recuperación con j módulo 3, las comparaciones locales del giro y las [últimas cotas enteras](CirculoBanda.lean). El fichero final presupone las desigualdades de recuento. El argumento de los arcos y las cotas externas quedan fuera de Lean.

Tras las dependencias de [la banda](BANDA_ONCE.md), compilar en orden SemillasBanda, ArbolBanda, CambiosBanda, CargoBanda y CirculoBanda con sus .olean en LEAN_PATH. Ejecutar desde esta carpeta

    python3 -B control_multiplicidad.py --ruta . --celdas 16 --bandas 64

El [control](control_multiplicidad.py) revisa cada posición de consulta de ambas tablas, también las pendientes, comprueba los redondeos en los extremos y contrasta el lema con giros racionales. [Evidencia y axiomas](evidencia_multiplicidad.txt).
