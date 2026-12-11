# Vicuñas. Contar visitantes aunque puedan llegar arbitrariamente tarde

Un visitante de un candidato positivo m es otro entero 1≤a<m cuya trayectoria pasa por un punto de la de m. Usamos el atajo T que divide por dos los pares y envía un impar x a (3x+1)/2. El plazo del candidato y el del visitante son relojes distintos.

**Resultado.** Entre los enteros positivos, la proporción que carece de un visitante en m mismo tiene densidad natural. Está entre **52,9829 % y 53,2578 %**. Dentro de 1 módulo 9 queda entre 78,5271 % y 80,5115 %, y dentro de 7 módulo 9 entre 98,3178 % y 98,8084 %. Se puede exigir a la vez cualquier progresión binaria fija compatible. La existencia y la fórmula para esta misma densidad ya están en el teorema 1 de Weaver con t=0. Las cifras actualizan el [censo ternario](LIMITES_PREDECESORAS.md) a 18 impares y reproducen exactamente la cuenta finita publicada por Weaver. [Comparación con Weaver y Barina](AUDITORIA_EXTERNAS.md). Para interpretarlas en enteros hace falta controlar también quién llega después de cualquier plazo dado.

## Cuántos puntos pueden recibir visitas tardías

Usamos el argumento de imagen pequeña de Lean Assurance Lab, que remite a Weaver. Para cualquier aplicación determinista, tome un conjunto finito I y R=Tᴸ(I). Si una trayectoria que empieza en I vuelve a un punto de I a tiempo ≥L, ya pasó por R y volverá a R a lo sumo L pasos después de ese punto. Fuera de R, anote el último r de R por el que pasó y la distancia **restante** hasta el siguiente retorno a R. La trayectoria desde r es única, así que ese par determina el punto. Contando también los puntos de R se obtienen a lo sumo (L+1)|R| sitios. [Lean Assurance Lab, §5, y referencia a Weaver](https://rstation.ai/problems/collatz/papers/229/v1).

Para I=[1,U] y 2ᴸ≤U hay una constante absoluta C tal que

    |Tᴸ(I)| ≤ C U qᴸ + (3/2)ᴸ + 1,       q=981/1000.

Cada palabra de L paridades ocupa una clase binaria. Con ≤3L/5 impares su imagen queda por debajo de U(3^(3/5)/2)ᴸ+(3/2)ᴸ por la fórmula afín. Las demás palabras tienen a lo sumo 2^(L H₂(3/5))(U/2ᴸ+1) representantes, donde H₂ es la entropía binaria. Las quintas potencias de las dos bases exponenciales son 27/32 y 3125/3456, ambas menores que q⁵.

## Pasar de las clases a los enteros

Fije c>1 y los primeros t pasos del candidato en [Y,cY). Todos los puntos considerados y todos los posibles visitantes iniciales están en [1,U], con U=⌈(cY+1)(3/2)ᵗ⌉. Un punto de llegada tiene a lo sumo 2ʲ preimágenes a distancia j. Por tanto, entre **todos los candidatos** la cantidad con algún visitante que llega tras L o más pasos está acotada por

    2^(t+1)(L+1) [C U qᴸ + (3/2)ᴸ + 1].

Para t fijo, primero divida por Y y haga crecer Y, después haga crecer L. El error tiende a cero, también dentro de cualquier progresión fija de densidad positiva. A L finito las compatibilidades son congruencias ternarias y la órbita de m se decide por una clase binaria. La comparación a<m es afín en m, de signo constante para m grande en cada clase. En el sitio inicial da exactamente la pendiente directa >1, omitiendo la palabra vacía. De este modo la densidad coincide con el límite de los censos finitos. El mismo argumento da densidad ordinaria en [1,Y] tomando U en función de Y, y sirve para uniones e intersecciones de los filtros en un número fijo de sitios.

En particular, para t≥122 el [encuentro triangular positivo](ADELANTO_TRIANGULAR.md) conserva una ganancia de al menos (0,78/9)·2⁻¹²² respecto de todos los supervivientes al descenso, incluso admitiendo visitantes de m a tiempo ilimitado en el filtro directo. Para la condición estricta a<m/K el mismo paso sirve cuando no hay palabra no vacía de pendiente K, en particular K=1 y 9. La interpretación para plazos crecientes exige una estimación relativa al tamaño de la población elegida. [Aplicación a las rampas](RAMPAS_SIN_TOPE.md).

[Contraste finito del lema de imagen](cotejar_visitas_sin_tope.py) · [Evidencia de las verificaciones](evidencia_visitas_sin_tope.txt).
