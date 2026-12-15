# Ratón y Leonas · Una garantía para todos los horizontes

15 de diciembre de 2026 · [Cruce por origen](FRACCION_EN_PIE.md) · [Recuperación](RecuperaFraccion.lean) · [Control entero](evidencia_recupera_fraccion.txt)

**En cualquier corte H≥25, por lo menos el 4 % de las clases que siguen sin bajar ya tenían un enlace afín con un menor al paso 25.** Se consideran conjuntamente los 6800 padres. Se cuenta una clase por resto módulo 9·2ᴴ. En cada padre por separado se certifica en Lean la garantía más débil de una clase por cada 2²², con redondeo hacia arriba.

Fijamos T en enteros positivos, x/2 en pares y (3x+1)/2 en impares, continuando tras alcanzar 1. El peso w cuenta entradas impares desde el paso cero. La [población viva](FRACCION_EN_PIE.md#población-y-condición) conserva en cada prefijo una pendiente al menos uno. Ésta es una afirmación de densidad condicional para cada plazo finito. Las poblaciones cambian con H. La estimación no determina el destino de un entero fijado ni el de una eventual órbita que nunca baje.

## El conteo se divide en dos partes

Si en el paso h el peso es w, la altura de la pendiente es x=3ʷ/2ʰ. Sea V(x,k) el número de continuaciones de longitud k en las que x nunca queda por debajo de 1, incluido el inicio. Al leer un par se divide por 2 y al leer un impar se multiplica por 3/2. Cada palabra determina un resto único en el padre, pues las dos elevaciones consecutivas difieren al final en una potencia impar de tres. Por tanto

    V(x,k) = 0                                      si x<1,
    V(x,0) = 1                                      si x≥1,
    V(x,k+1) = V(x/2,k) + V(3x/2,k)                si x≥1.

V es creciente en sentido amplio respecto de x y V(x,k+1)≤2V(x,k). La primera propiedad conserva cualquier palabra admisible, la segunda borra su última letra.

En 25 ponemos Vᵢ(k)=V(3ⁱ/2²⁵,k). Aᵢ cuenta las clases vivas de peso i y Bᵢ las que además ya tienen F. El [conteo de las dos columnas](FRACCION_EN_PIE.md) usa el mismo parámetro para cada enlace y cada comprobación de altura.

| i | Aᵢ | Bᵢ | 25Bᵢ−Aᵢ |
|---:|---:|---:|---:|
| 16 | 353195 | 191912 | 4444605 |
| 17 | 673170 | 114143 | 2180405 |
| 18 | 511005 | 38035 | 439870 |
| 19 | 275115 | 8930 | −51865 |
| 20 | 111600 | 2730 | −43350 |
| 21 | 34085 | 1005 | −8960 |
| 22 | 7655 | 270 | −905 |
| 23 | 1195 | 45 | −70 |
| 24 | 115 | 0 | −115 |
| 25 | 5 | 0 | −5 |

En H=25+k la población viva es la suma de AᵢVᵢ(k). El número de esas clases con enlace ya en 25 es la suma de BᵢVᵢ(k). Conservamos el encuentro al restringir el parámetro. Las visitas nuevas después de 25 quedan fuera del numerador. Se necesita que la suma ponderada de la última columna sea no negativa para todo k.

## Cómo comparar dos alturas para cualquier plazo

Para y≥1, R(x,y,t) cuenta las palabras de longitud t que alcanzan la altura y o la superan antes de caer por debajo de uno. Tras el primer éxito cuentan todas las terminaciones. Para todo k se cumple

    R(x,y,t) V(y,k) ≤ 2ᵗ V(x,k).

Si x≥y se usa monotonía. Si x<1 falla el intento desde el comienzo. Para 1≤x<y el caso t=0 tiene R=0 y el caso k=0 usa R≤2ᵗ. Cuando quedan letras en los dos relojes se suman las dos desigualdades para x/2 y 3x/2 con tiempos t−1 y k−1. Se termina usando V(y,k)≤2V(y,k−1). Así el argumento cubre también los plazos k menores que t.

Tomamos t=80. Para x=3ⁱ/2²⁵ e y=3ʲ/2²⁵, cada fila siguiente satisface a R(x,y,80) ≥ b 2⁸⁰. Por ello a Vᵢ(k) ≥ b Vⱼ(k) para todo k. La presencia de 80 en el cálculo sólo limita el ensayo de recuperación.

| i | j | a | b |
|---:|---:|---:|---:|
| 16 | 19 | 3894366 | 51865 |
| 16 | 20 | 550239 | 2442 |
| 17 | 20 | 1642162 | 40908 |
| 17 | 21 | 538243 | 4420 |
| 18 | 21 | 156472 | 4540 |
| 18 | 22 | 95028 | 905 |
| 18 | 23 | 22918 | 70 |
| 18 | 24 | 119069 | 115 |
| 18 | 25 | 16754 | 5 |

Los nueve términos de la derecha cubren exactamente los déficits. A la izquierda se usan los excedentes de 16 y 17, y quedan 29629 unidades de peso 18. Esto demuestra la cota del 4 %. La comparación de poblaciones no asigna a un origen el visitante de otro.

## La cota por padre

En un padre de peso w en 16, elegir la primera visita certificada en [la tabla de 6800](ENLACE_PREVIO.md). Tras d pasos adicionales, con v impares, la pendiente inicial x se ha multiplicado por 3ᵛ/2ᵈ. Llamamos z al resultado. Si t impares bastan para recuperar x, entonces 3^(v+t)≥2^(d+t). La racha elegida permite copiar todas las continuaciones admitidas desde x. Para cualquier k≥t se obtiene

    V(x,k+d) ≤ 2^(d+t) V(x,k−t) ≤ 2^(d+t) V(z,k).

Para k<t bastan V(x,k+d)≤2^(k+d) y V(z,k)≥1. El plazo de encuentro satisface d≤9. En los 6800 testigos puede tomarse d+t=22. Cada continuación viva desde z conserva la visita de esa rama. Por eso, para todo H≥25, el número de clases vivas en el padre queda acotado por 2²² veces el de las enlazadas.

## Mejorar de 2²² a 63159

En vez de imponer una racha entera, se admiten todas las recuperaciones de la altura inicial en t=80 pasos. Si el enlace ya existe tras d pasos en una rama de altura z, la fracción garantizada por esa rama en todo corte posterior es al menos R(z,x,80)/2^(80+d). Se aplica la comparación anterior con destino x, y se usa V(x,k+d)≤2ᵈV(x,k). Las ramas en que F aparece por primera vez son disjuntas. Sus fracciones se suman.

En 6775 padres basta **una** de las primeras visitas para alcanzar 1/63159. Las 28 ternas de peso inicial, fecha y peso de la visita están en [RecuperaPadres](RecuperaPadres.lean). En los otros 25 padres el peso inicial es 15 y d=9. En cada uno hay cuatro visitas de un solo paso del menor con peso final del origen 16. Las palabras tienen un único impar en la primera, tercera, quinta o séptima posición. Las cuatro contribuciones juntas superan 1/63159. La suma sobre todas las primeras visitas en el [control independiente](control_recupera_fraccion.py) alcanza al menos

    306256213474074803313 / 19342813113834066795298816.

El mínimo de esta estimación se alcanza en esos 25 padres. La fracción se refiere a la cota, sin pretensión de optimalidad. En el propio corte 25 las proporciones observadas por padre van de 2/255 a 89/170.

## Qué se verifica

* [FraccionEnPie](FraccionEnPie.lean) prueba la comparación por racha, la igualdad del conteo en una rama ya enlazada y la inclusión de esa rama en su padre. [FraccionPadres](FraccionPadres.lean) verifica la cota de 2²² para cada fila y la aplica a la lista de Lean.
* [RecuperaFraccion](RecuperaFraccion.lean) demuestra la desigualdad de recuperación y la cota del 4 % para las dos sumas con los coeficientes de la tabla. Los coeficientes proceden de dos conteos exactos externos. La correspondencia de esas dos columnas con los 6800 padres es el tramo sin formalizar para la cota conjunta.
* [RecuperaPadres](RecuperaPadres.lean) verifica la cota 1/63159 en toda la lista de Lean, independientemente de esas dos columnas. En cada paso abre los dos restos del índice, propaga los pesos y comprueba que las ramas enlazadas cuentan por separado. La definición de enlazadas en Lean exige F en la hoja final. Las ramas usadas en la demostración ya tienen F a más tardar en 25.
* El [control entero](evidencia_recupera_fraccion.txt) vuelve a calcular R hacia adelante, comprueba las nueve desigualdades y las contribuciones por padre, y compara las dos sumas hasta H=256. La prueba para todo plazo se obtiene por inducción.

En Lean 4.32.2 se usan a lo sumo propext, Classical.choice y Quot.sound. Compilar en orden con LEAN_PATH como en [el corte 25](ENLACE_PREVIO.md#reproducción), con CertificaEnlacePrevio.olean generado en el directorio temporal.

    lean -o "$directorio/FraccionEnPie.olean" FraccionEnPie.lean
    lean -s 65536 -j 2 -o "$directorio/FraccionPadres.olean" FraccionPadres.lean
    lean -o "$directorio/RecuperaFraccion.olean" RecuperaFraccion.lean
    lean -s 65536 -j 2 -o "$directorio/RecuperaPadres.olean" RecuperaPadres.lean
    python3 -B control_recupera_fraccion.py --ruta . --plazo 80
