# Tritonas · El signo se lee en las hojas

[La fila que perdió la marca](RUPTURA.md) · [Identidad en Lean](Hojas.lean) · [Control independiente](control_hojas.py) · [Resultados](evidencia_hojas.txt) · [Cortes](hojas_20261213.jsonl) · [SQLite](VARIACIONES.md)

**Una misma mejora puede aumentar o disminuir la cantidad de clases indecisas según las cifras que se tienen delante.** En estas tres filas de Tritonas, el signo de la interacción entre precisiones se obtiene contando las hojas aceptadas y rechazadas del árbol de la marca.

## El cambio de signo a la vista

Se mantienen S, el atajo T, los relojes y las tres filas L=6,7,11 de [la segunda marca](RUPTURA.md). El descenso de H₄ y la fusión son los mismos. Si k=v₃(x+1) y u=2ᵏ(x+1)/3ᵏ, los casos sin descenso tienen k≥5. La marca exacta en estos casos acepta u≡1 mod 3 o u≡56 mod 81. Es suficiente pedir P(x) también en un conjunto mayor. Así, cualquier ampliación de esta marca sigue dando una equivalencia con Collatz. Usamos sólo esa dirección de inclusión.

Comparar la marca media, que permite u≡2 mod 27 en la segunda condición, con la exacta. Se mantienen J=13 cifras ternarias. En cada línea ambas reglas se aplican a la misma población, con igual peso por resto de x módulo 2ʰ·3ᴶ en las tres filas. Una clase es posible cuando se sabe que entra o todavía admite una prolongación que entra.

| h | Indecisas con media | Indecisas con exacta | Cambio | Posibles con media | Posibles con exacta |
|---:|---:|---:|---:|---:|---:|
| 14 | 8961 | 8602 | −359 | 74633 | 69883 |
| 15 | 9549 | 9386 | −163 | 145075 | 135851 |
| 16 | 10725 | 10954 | +229 | 285959 | 267787 |
| 17 | 13077 | 14090 | +1013 | 567727 | 531659 |

En h=16 se descartan **18172** preguntas posibles más al afinar la marca, mientras **229** clases adicionales quedan indecisas en el balance. El conjunto de posibles sólo puede reducirse por inclusión. La frontera donde coexisten dos respuestas puede crecer o disminuir. Se comparan conteos dentro de cada línea. Al cambiar de línea hay que dividir por el total correspondiente.

## Cualquier árbol finito de unidades

Para el cálculo de precisión basta cualquier marca no constante definida módulo 3ᵈ sobre las unidades. La interpretación como reducción de Collatz requiere además justificar su suficiencia. Leer u desde las cifras bajas y cortar cada rama tan pronto como la respuesta sea constante. La raíz tiene dos hijos, porque 3∤u. Cada otro nodo interior tiene tres. Denotar por R el número de nodos interiores, incluida la raíz, por B el número de hojas que rechazan menos el de hojas que aceptan y por ρ la proporción de unidades aceptadas. Las hojas se cuentan una a una aunque sus profundidades sean diferentes.

Para h≥14 y J≥d+9, en una fila de masa uno sean p=2^(L+1−h), q=3^(1−J) y A=3^(1−τ) con τ=7,5,8 según L. La fracción de restos indecisos es exactamente

    U_L(h,J) = ρ A p + (R/2) q + (B/4) p q.

En una marca constante se usan R=B=0 por convenio. La raíz entonces ya es hoja y no hay interacción.

**Prueba.** Cada nodo interior v a profundidad i>0 se observa cuando k=J−i y la unidad tiene el prefijo dado. Su masa es (2/3^(J−i))/(2·3^(i−1))=q. A la raíz le corresponde k≥J, también de masa q. Los casos son disjuntos. Todos tienen k≥10, por lo que falla el descenso. Si rᵥ es la probabilidad de aceptar entre las prolongaciones uniformes del nodo, llamar T₀ a la suma de los rᵥ interiores. La masa de las marcas desconocidas es Rq y la parte efectivamente aceptada de ella es T₀q.

Por independencia de las dos bases, los casos en que falta sólo la fusión pesan p(ρA−T₀q), aquéllos en que falta sólo la marca pesan (1−p)Rq/2 y los que exigen las dos pesan pRq. El coeficiente de pq es R/2−T₀.

Poner bᵥ=1−2rᵥ. Una hoja que acepta vale −1 y una que rechaza +1. Cada nodo interior vale el promedio de sus hijos. Sumando los valores de todos los hijos se obtiene, por un lado, el doble del valor de la raíz más tres veces la suma de los demás interiores. Por el otro, se obtiene esa última suma una sola vez más B. Al restar queda

    2 Σ_interiores bᵥ = B,     R/2−T₀ = B/4.

[Hojas.raiz](Hojas.lean) certifica esta identidad racional para árboles finitos de raíz binaria y ramas ternarias, bajo las definiciones de sesgo y suma de valores interiores. La traducción de la precisión al árbol y el conteo por congruencias son pruebas escritas.

## Qué cambia al abrir las dos bases

El total D=49·2^(h−11)·3^(J−1) reúne las tres filas. Si la marca se lee módulo 81, sea m el número de unidades admitidas de las 54. Multiplicando la fórmula de cada fila por su tamaño y sumando,

    D U = 31m·3^(J−11) + 49R·2^(h−12) + 3B/2.

Para una marca de profundidad arbitraria sustituir m por 54ρ. La diferencia entre el beneficio marginal de una cifra binaria antes y después de conocer una ternaria es

    U(h,J) − U(h+1,J) − U(h,J+1) + U(h+1,J+1) = B/(2D).

Las dos cifras se ayudan si B<0, hay beneficio independiente si B=0 y disminuye el beneficio de la segunda si B>0. También se puede cambiar el signo sin cambiar la inducción que garantiza la suficiencia de las preguntas.

| Marca | Además de u≡1 mod 3, aceptar | m | R | B | Indecisas en 14,13 |
|---|---|---:|---:|---:|---:|
| Todas | cualquier unidad | 54 | 0 | 0 | 15066 |
| Extra | 2 o 5 mod 9 | 45 | 2 | −2 | 12944 |
| Corta | 2 mod 9 | 36 | 2 | 0 | 10436 |
| Media | 2 mod 27 | 30 | 3 | 2 | 8961 |
| Exacta | 56 mod 81 | 28 | 4 | 4 | 8602 |

De media a exacta el cambio de **conteo** es 49·2^(h−12)+3−62·3^(J−11). Por eso con J=13 las dos líneas contiguas h=15 y 16 dan signos opuestos. Por separado, B compara precisiones dentro de una misma marca. Son dos comparaciones diferentes.

## Controles y alcance

El [control](control_hojas.py) recorta directamente cada uno de los 2¹⁸−2 árboles no constantes sobre unidades módulo 27. Por separado suma el sesgo de los prefijos mixtos sin construir hojas. Los dos cómputos coinciden. Hay 82436 funciones con B=0 y 89853 de cada signo estricto. Para las cinco marcas de la tabla se obtienen también las seis categorías de decisión por capas de valoración en los 35 módulos del [ensayo anterior](RUPTURA.md). La marca exacta reproduce los datos anteriores fila a fila.

    lean Hojas.lean
    python3 -B control_hojas.py --profundidad 3 --bits 20 --ternarias 17

La ley utiliza que cada nodo interior tiene la misma masa q al perder la precisión de la unidad y que la fusión decide la mitad de los casos binarios ya visibles. Si otro intercambio altera esas propiedades, hay que volver a medir ambas. Nada de esto prueba la convergencia de los sitios elegidos.
