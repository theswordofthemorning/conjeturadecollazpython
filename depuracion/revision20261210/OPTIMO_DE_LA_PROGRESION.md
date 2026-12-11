# Vicuñas. El menor visitante de 3 mod 24 puede valer exactamente 64x+35

Sea T el atajo positivo de Collatz y sea A la progresión 3 módulo 24. Un visitante a llega a un sitio de x cuando Tʰ(a)=Tʲ(x), con 0≤h≤D y 0≤j≤H. Para cada unidad positiva x módulo tres hay un visitante de A de tamaño ≤64x+35 con H=5 y D=37. **La pendiente 64 y el término 35 son óptimos, incluso si se permite elegir dos relojes uniformes mayores.** Para todo H≥2 y D≥8 fijos hay infinitos x cuyo menor visitante de A dentro de esos relojes es exactamente 64x+35. La [cota superior](COBERTURA_TERNARIA_ADAPTATIVA.md) y la cota inferior se refieren al mismo mapa y a la misma progresión.

Sirve cualquiera de las dos fracciones r/q siguientes. Se toman los x de la progresión

    x ≡ −1 mod 2^(H+3),       qx ≡ r mod 3^(D+1),

con x≥(1+r/q)(1+2ᴰ). Las dos condiciones son compatibles por el teorema chino del resto. El visitante 64x+35 llega en ocho pasos a T²(x). En la misma ventana los orígenes de cualquier tipo hasta 2x son exactamente cuatro, descritos en la [ficha de las ventanas](VENTANAS_SIN_MENORES.md).

| Referencia r/q | Numerador de origen | Corte positivo b | Corte firmado | h | j |
|---|---:|---:|---:|---:|---:|
| 737902/6385 | 47449203 | 6673043 | −4 | 8 | 2 |
| 784445/11513 | 50607435 | 7117570 | −4 | 8 | 2 |

## Sustituir el destino por una referencia racional

La [reducción de precisión](PRECISION_DEL_COSTE_OPTIMO.md) permite sustituir D+1 por max(2,⌈(D−1) log₃2⌉) en el módulo ternario. La prueba que sigue construye primero el inventario exacto que hace posible esa reducción.

En el prefijo de x todos los pasos son impares. Su sitio j es (3/2)ʲ(x+1)−1. Una palabra de h pasos del visitante con sₕ impares determina una función afín del origen en x de pendiente R=2^(h−j)3^(j−sₕ). Sustituyamos x por z=r/q, con q positivo impar, 3∤rq y la fracción reducida. En el numerador sobre q, un tramo físico sigue el mapa entero T_q(n)=n/2 en pares, (3n+q)/2 en impares. Los valores de referencia de los orígenes pueden tener cualquier signo.

Si h<j, al invertir los h pasos desde −1 se llega a un entero negativo c. La integridad de cada inversión impar se conserva porque el sitio de x difiere de −1 por un múltiplo de 3ʲ y la inversión gasta a lo sumo un trit por paso. El resto módulo ocho se conserva al comparar los dos caminos inversos, pues el sitio físico también es −1 módulo ocho. Para un visitante de A se tiene c≡3 mod 24, luego |c|≥21. Si hay v pasos pares en esa palabra, |c|≤2ᵛ. Cada inversión impar desde un negativo legal conserva o reduce su magnitud y cada duplicación la duplica. Por tanto v≥5 y R=(3/2)^(j−h)3ᵛ>90.

Si h≥j, invirtamos primero los últimos j pasos. Los dos destinos (3/2)ʲ(z+1)−1 y −1 dan un corte positivo b/q y uno firmado −d. Si hay v pares en estos pasos, la diferencia de las dos referencias en el corte es (z+1)3ᵛ. Se obtiene

    b=(r+q)3ᵛ−qd,       1≤d≤2ᵛ,       b≥r.

El tramo firmado sigue T ordinario desde −d hasta −1. Se puede cortar al primer −1, pues cada paso adicional allí es impar y prolonga a la vez las dos trayectorias físicas en la rampa. Quedan t=h−j pasos antes del corte, con s impares. El numerador a₀ de origen es entero y sigue T_q hasta b. Para ver la integridad, compare con el camino físico multiplicado por q. La diferencia en el corte es (qx−r)3ᵛ y cada inversión impar consume a lo sumo un trit de los D+1 disponibles. Tras invertir l pasos la diferencia contiene además el factor 2ˡ. Como q es impar, los primeros t pasos al volver hacia delante tienen la misma paridad física. En los orígenes de A también se conserva 3∣a₀. Durante los últimos j pasos las paridades se leen en el tramo firmado por la misma divisibilidad binaria. Si faltan letras para comprobar el prefijo OOE, las suministra la continuación impar del destino.

La pendiente y el origen físico vienen dados por

    R=2ᵗ3^(v−s),       a=(a₀+R(qx−r))/q.

La identidad afín del corte generaliza el [argumento con referencia entera](COSTE_DE_CONFLUENCIA.md). La diferencia esencial al usar denominadores es que un numerador negativo podría entrar en los positivos bajo T_q.

## Certificado finito para todos los relojes

Un salto de negativo a positivo sólo puede salir de −e con e impar y 0<3e<q. El siguiente sitio es (q−3e)/2. Se recorren sus órbitas hasta enlazar con una órbita resuelta o cerrar un ciclo. Ninguna alcanza un corte positivo de las dos referencias de la tabla. El cero es fijo. En consecuencia todo a₀ que interviene es positivo, a cualquier longitud.

Para un origen positivo, 3ˢa₀≤2ᵗb, por la corrección aditiva no negativa de T_q. Como b<(r+q)3ᵛ, necesariamente a₀<(r+q)R. Basta por tanto examinar 0<a₀<64(r+q) para encontrar todas las pendientes ≤64. En el tramo de t≥3 el prefijo OOE exige a₀≡3q mod 24. En tres pasos llega a (9a₀+5q)/8. Cuando t<3 se invierten sus t pasos iniciales impares desde los cortes posibles, todos acotados por el valor tras dos pasos impares desde el techo de la caja. En ambos casos se verifican las tres paridades físicas.

Para generar los cortes, empiece con d=1 en grado cero. Cada magnitud de grado v se duplica y luego se aplican cero o más inversiones impares d↦(2d+1)/3 mientras sean enteras y d>1. Esto da exactamente las magnitudes que llegan por primera vez a −1 con v+1 pares. Su último paso par, al leer el camino hacia atrás, da la construcción inversa. El cotejo vuelve a recorrer cada magnitud generada en el sentido directo. Los intervalos de cortes de distintos grados son disjuntos y su extremo inferior (r+q)3ᵛ−q2ᵛ crece sin cota. Para un sitio positivo dado sólo se necesitan finitos grados.

La respuesta a «alcanza algún corte» se reutiliza en cada sitio compartido. Si una órbita positiva repite sitio, una vuelta completa tiene ganancia directa 3ˢ/2ᵗ<1, pues contiene un impar y su aditivo es positivo. Repetir la vuelta aumenta el coste del visitante. El plazo de ejecución aborta una órbita sin certificar. Ninguno de los casos documentados agotó ese plazo.

En la primera referencia se examinan 1 984 766 numeradores OOE y en la segunda, 2 122 555. En cada una sólo un numerador alcanza un corte desde el paso tres. Tras incluir los tramos t<3, la menor pendiente es 64 y en ese valor el menor numerador es 64r+35q. El tramo firmado −4,−2,−1 se une a un prefijo positivo de seis pasos. El origen físico resultante es 64x+35. Su legalidad directa para todo x≡7 mod 12 y los nueve valores del camino se comprueban en la [ficha del escalón](ESCALON_SESENTA_Y_CUATRO.md).

## Umbral físico y comprobaciones

En 1/1, 112/5, 137/7, 40/11 y 2426/1 también se ejecutó una segunda enumeración desde todos los múltiplos de tres de la caja. Esta versión recorre cada camino completo y detecta los cortes resolviendo la división en cada sitio. En los cinco casos coincidió la fila ganadora completa con el programa que reúne los caminos en una memoria común.

Para h≥j y R>K con K=64 o K=2, se tiene R−K≥K/2ᴰ cuando D≥8. Si R es entero, basta la distancia uno. Si tiene denominador 3ᵘ>1, este denominador es <2ᵗ/K y R−K≥1/3ᵘ. Como a₀>0, para x≥(1+z)(1+2ᴰ) se obtiene a>R(x−z)≥Kx+K. Para K=64 esto supera 64x+35. Para h<j, escribir la fórmula afín de los h pasos físicos da a≥Rx−(2ʰ−1)/3. En efecto, el aditivo tras dividir por 3^sₕ es a lo sumo la suma de 2ⁱ/3 para i<h, y el aditivo del destino en la rampa es no negativo. La brecha R>90 también descarta esos orígenes para el mismo umbral.

La [verificación entera](cotejar_coste_racional.py) recupera los resultados de dos referencias enteras y una racional de control. Reconstruye además árboles físicos completos sin usar el corte firmado. En H=4 y D=10, ambas referencias dan x=25 161 343 y menor visitante en A igual a 1 610 325 987. [Salida completa](evidencia_coste_racional.txt). [Lean](VicunasCosteRacional.lean) certifica la identidad del corte escalado y la desigualdad que hace finita la caja. La clasificación exhaustiva y el argumento sobre los restos tienen prueba escrita y cotejo computacional.
