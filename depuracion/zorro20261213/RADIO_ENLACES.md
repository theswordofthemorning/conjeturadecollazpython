# Ratón, Leonas, Cigarras y Vicuñas · Frecuencias a distancia acotada

17 de diciembre de 2026 · C256, B247 y A246 · [Motivación](CUATRO_INTERMEDIOS.md#a245--dos-reglas-y-dos-plazos)

## C256 · ¿Hay una frecuencia calculable?

En T positivo se divide al par por dos y se lleva al impar a (3x+1)/2, incluso tras 1. En la [red de terminales](MINIMO_DESTINO.md) están los lados 9k+2 y 81k+20 de índices 0≤k<L. Un enlace exige una hoja terminal común. Cada lado dispone de las fechas desde cero hasta su plazo, más todas las bajadas P,D,R,V. Tomar L=2^(h+1). Se vota una vez por cada p en [L/2,L) con p≡3,5,7 módulo 8. El origen es el derecho 81p+20 de código w=2p+1. Hay 3L/16 votos para h≥3.

**Teorema.** Fijar un plazo para w, otro para los demás lados y un presupuesto de r enlaces. La fracción de votos que alcanzan algún [elegido](INDUCCION_IMPARES.md) de código inferior tiene límite racional calculable cuando h crece. El error en el número de votos respecto a ese límite multiplicado por 3L/16 es O(h). Vale para cualquier combinación booleana finita de estas preguntas, incluso si se añade la condición de que w lea por sí mismo una hoja de código inferior.

En particular, la **distancia exacta** j se obtiene restando los presupuestos j y j−1. La propiedad de la [familia anterior](CUATRO_INTERMEDIOS.md) de estar aislado a 18 incluye una condición adicional. Aquí sí se puede pedir que no haya descenso en un número fijado de enlaces a 18 y que las distancias a 19 sean cinco y cuatro según la ampliación. Su frecuencia tiene límite racional estrictamente positivo por la cota inferior de aquella familia. No se condiciona a ser mínimo en una red de plazo creciente.

## B247 · Acotar las ramas y conservar las decisiones verticales

Sea H el mayor plazo. Todo origen x satisface x+1≤162p. En una cadena libre que llegue a un valor y≤3p cualquier terminal t posterior da un índice distinguido l≤t/3≤p. Su [código](AISLAMIENTO_RED.md#un-índice-distinguido-por-terminal) es inferior a w y su lado está admitido. Si queda un enlace, esa rama basta para terminar. Para estudiar una conexión de r pasos se comprueba primero si el vértice actual ya sirve. Si no, sólo se exploran hojas cuando queda al menos un paso. Una conexión por una hoja tan baja se puede sustituir por la conexión directa al elegido de la hoja.

Para terminar en t>3p desde la fecha j se necesitan **menos de 14+2j bajadas**. En efecto 4(y−1)≤3(x−1) en cada bajada y 2(T(x)+1)≤3(x+1). Dos bajadas compensan un paso pues 9·3<16·2. Otras catorce dejarían t−1≤162p·(3/4)^14<3p. La misma cota vale para cualquier visitante de una hoja alta. [Lean](RadioEnlaces.lean) prueba el recorte y la profundidad, también en el borde t=3p para el recorte. [Axiomas](evidencia_lean_radio_enlaces.txt).

Por tanto se puede desplegar un árbol finito para cada voto. Para las hojas altas se invierten las ramas libres y las ordinarias del posible vecino por [las fórmulas de B246](CUATRO_INTERMEDIOS.md#cómo-se-certifica-la-búsqueda-en-una-familia-infinita). Se filtran el tipo de origen, k<L, el plazo que le corresponde y las condiciones de elección. A plazo distinto para w se comprueba también si el visitante es w. En todas las ramas las expresiones son afines racionales en p con pendiente positiva. Los recorridos innecesarios, incluso las repeticiones, se pueden dejar en el árbol. La profundidad queda acotada en términos de r y H solamente.

### El signo que no cabe en un módulo fijo

Para x entero no nulo, escribir x=2^j u con u impar. Definir χ(x) como el signo de (−1)^j u módulo 4, con 1 positivo y 3 negativo. Esta función es multiplicativa y se extiende a racionales no nulos por división. La prueba para la parte impar positiva figura también en RadioEnlaces.producto. La condición de color para V desde a es χ(a+1)=1. Si a+1=c(p−q), se pregunta por χ(p−q) y se multiplica por χ(c).

Fuera de esos signos, las condiciones aritméticas se resuelven por congruencias, puntos aislados y desigualdades afines en p y L. Los cortes son de la forma p<αL+b, con α,b racionales, o variantes con igualdad. Sustituirlos por αL altera O(1) votos en cada frontera. Se separan intervalos de p/L y progresiones p=a+mn. Los puntos excepcionales donde algún argumento se anula aportan O(1).

En cada progresión, el signo de una forma A+Bn, tras eliminar denominadores, queda fijado si ν₂(A)+2≤ν₂(B). Si ν₂(A)=ν₂(B)−1, alterna con n. En el resto de los casos se reduce a un múltiplo fijo por una forma de pendiente impar. Para cada orden j≥0, las partes impares 1 y 3 módulo 4 se reparten entre dos clases módulo 2^(j+2), una para cada signo. La diferencia en un intervalo de longitud N es O(log(2+N)). Se cuentan órdenes hasta ⌈log₂ N⌉ y los superiores juntos dejan a lo sumo un entero.

Si quedan dos raíces racionales **distintas** sin decidir, dividir n por paridad y repetir. Esto termina. En una progresión de módulo m un signo pendiente exige ν₂(a−q)≥ν₂(m)−1. Dos pendientes exigen esa misma cota para la diferencia de sus raíces, de orden finito. Las raíces iguales se tratan con un único signo común. Al quedar sólo una se reparte el peso por mitades, con el error anterior. Hay un número fijo de progresiones, así que la suma de pesos es racional y el error total es O(h). El procedimiento no supone independencia entre signos.

## A246 · Comparación exacta de un enlace

Se fijan plazos iguales H en todos los lados. F exige que w lea una hoja de código distinguido inferior. G permite que algún elegido inferior lea la misma hoja de w. La intersección es F y el hueco es 1−G. El exceso sobre el producto de frecuencias es F(1−G). Se comparan H=0 y H=1 y se contrasta también H=2. La columna adicional es disjunta de F.

| H | F | G−F | G | G en porcentaje |
|---:|---:|---:|---:|---:|
| 0 | 239857/1572864 | 139/110592 | 2176505/14155776 | 15,3754 |
| 1 | 3298541/12582912 | 30598777/1019215872 | 148890299/509607936 | 29,2166 |
| 2 | 29334421/100663296 | 10309403533/220150628352 | 18615945565/55037657088 | 33,8240 |

El cambio de ganancia de 0 a 1 es 29317753/1019215872 y de 1 a 2 es 3700067701/220150628352. Para un enlace L no afecta a la admisión del visitante menor. Por tanto las proporciones son también densidades naturales relativas a los índices derechos elegidos. Son **cálculos exactos externos** sobre las clases de la prueba escrita.

* En H=0 el primer contraste es p=509. El código 1019 lee 27499 y 2175, de códigos 1019 y 1450. El elegido 287 lee 3867 y 2175. Los orígenes 41249 y 11603 se encuentran en 27884 tras 18 y 13 pasos ordinarios. El primero llega a 1 en 60.
* En H=1 el primero es p=39. El elegido 47 alcanza en cuatro pasos ordinarios el origen 3179 del código 79. Ambos leen 2119. El código 79 llega a 1 en 53 pasos.

El [cálculo por progresiones](densidad_enlaces.py) decide desigualdades por pendientes y en empate por constantes. Invirtiendo, se descartan pendientes demasiado grandes incluso para el mayor origen inferior. Las variables de signo se conservan al subdividir una clase. El [segundo control](control_radio_enlaces.py) recalcula cada peso, prueba un representante por cada parte final mediante el reloj de pares e inversión entera y contrasta todos los índices elegidos p<131072 por barrido creciente de lectores. También se incluyen p=3,5,7. En h=16 se cuentan 3778, 7184 y 8307 aciertos de G entre 24576 votos. [Evidencia](evidencia_radio_enlaces.txt) y [cruces por franja](cruce_radio_enlaces_20261217.jsonl).

## Alcance y reproducción

El número de clases y la constante del error dependen de los plazos y del radio. Quedan fuera de este argumento las componentes de distancia ilimitada y la sustitución de H por ⌊6h/5⌋. La reducción a un elegido menor necesita la inducción para heredar la llegada a 1.

Desde esta carpeta preparar Lean como en [el control anterior](CUATRO_INTERMEDIOS.md#reproducción), usando RadioEnlaces como objetivo. Para la aritmética exacta usar

```sh
set -eu
R=$(mktemp -d)
python3 -B densidad_enlaces.py --plazos 0 1 2 --lector --celdas "$R" > "$R/cuenta"
python3 -B control_radio_enlaces.py --celdas "$R" --plazos 0 1 2 --altura 16 --salida "$R/votos" >> "$R/cuenta"
cmp "$R/cuenta" evidencia_radio_enlaces.txt
cmp "$R/votos" cruce_radio_enlaces_20261217.jsonl
```
