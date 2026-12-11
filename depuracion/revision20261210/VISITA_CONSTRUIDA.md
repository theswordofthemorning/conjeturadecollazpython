# Vicuñas. Una clase donde el cuarto vecino llega antes del descenso para cada rampa larga

En el atajo positivo, T divide los pares por dos y lleva los impares a (3n+1)/2. Sean m=2ᵗu−1, u positivo impar, t≥3 y 3ᵗu≡3 módulo 4. Fijamos uno de los dos sectores, 3^(t−2)u≡3 o 7 módulo 8, y tomamos la densidad natural al recorrer u dentro de él. D(m) es el primer paso en que el candidato cae estrictamente por debajo de m, con valor infinito si nunca ocurre. Un encuentro equilibrado exige el mismo valor y el mismo número de salidas impares en el mismo paso del atajo.

**Resultado.** Para cada t≥3 y en cada sector hay una clase binaria entera en la que m−4 se reúne de forma equilibrada con m antes de D(m). Se necesitan a lo sumo 21t bits adicionales después de fijar el sector. La densidad de visita del cuarto es al menos 2⁻²¹ᵗ. Para t≥100 también está acotada superiormente por 3 exp(−9t/800). La cota superior es la de [visitas con reloj del alumno ilimitado](../revision20261209/RADIO_ANTES_DEL_DESCENSO.md). El límite inferior exhibe una clase de enteros positivos, incluidos sus primeros representantes. El argumento también admite cualquier prefijo adicional de longitud **fija** si se toma t suficientemente grande en función de ella.

## Cómo escoger el paso siguiente

Escribamos t=3b+r con 0≤r≤2. Al cabo de 3b pasos el cuarto está en (9/8)ᵇ(m+1)−5 con 2b impares, por la identidad T³(8v−5)=9v−5. En t el candidato está en (3/2)ᵗ(m+1)−1 con t impares. En j₀=t+3, ambos prefijos están determinados por el sector. Sean x el sitio del cuarto, y el del candidato, s y q sus pesos. Al aumentar u en 8, x aumenta en 3ˢ e y en 3ᑫ. En particular se puede elegir el próximo bit de cualquiera de los dos. Más generalmente se puede fijar cualquier resto de uno de los sitios módulo 2ᵏ escogiendo exactamente una entre las 2ᵏ extensiones. Esto sigue valiendo tras cada elección.

En j₀ escribimos y=3ᵍx+d con g=q−s. Como tras los primeros 3b pasos del cuarto quedan r+3 pasos, y tras los t del candidato quedan tres, se tiene b−3≤g≤b+5. En adelante se distinguen dos fases.

**Igualar los pesos.** A nivel i>0 pongamos p=3ⁱ, z=d−(p−1) y e=v₂(p−1). Si d es impar, elegir x impar hace que y sea par y reduce el nivel en uno. Si d es par se pueden elegir los dos impares o los dos pares. Un paso impar común envía z a 3z/2. Un paso par común envía z a (z−(p−1))/2.

- Si z≠0 y v₂(z)≤e+2, se hacen v₂(z) pasos impares comunes. Ahora d es impar.
- Si z=0 o v₂(z)>e+2, se hacen dos pasos impares comunes y un paso par común. Justo antes del paso par, z todavía es divisible por 2^(e+1). Después tiene valoración e−1. Se hacen e−1 pasos impares comunes y d es impar.
- Se elige entonces el impar del cuarto y el par del candidato. En cada nivel hay a lo sumo e+3 pasos contando esta última elección. Durante la preparación el producto de pendientes de cada prefijo es ≥1, incluso al pasar por los dos impares y el par, cuyo producto es 9/8.

Para i impar, v₂(3ⁱ−1)=1. Para i par es 2+v₂(i), por factorizar sucesivamente diferencias de cuadrados a partir de 3²−1. Así la suma de los e para 1≤i≤g es g+⌊g/2⌋+Σ v₂(i)≤5g/2. Se llega a nivel cero en L≤6g pasos. El cuarto sólo gana pendiente entre niveles y el candidato la pierde, a lo sumo, por el factor 2ᵍ.

**Cerrar la distancia con pesos iguales.** Ahora ordénense los dos sitios en a y a+n, n≥0. Si n es par positivo, háganse los dos pares para obtener distancia n/2. Si n≡1 módulo 4 con n>1, elíjase a≡1 módulo 4. Las palabras de dos pasos son impar-par y par-impar, y la distancia pasa a (3n+1)/4. Si n≡3 módulo 4, elíjase a≡2 módulo 4. Las palabras se intercambian y la distancia pasa a (3n−1)/4. En los dos casos los pesos vuelven a coincidir. Para n=1, a≡4 módulo 8 da la fusión en tres pasos con un impar en cada lado. Para n=0 ya se terminó.

## Por qué alcanza la altura

La pendiente de un prefijo de j pasos y v salidas impares es P=3ᵛ/2ʲ. Un sitio de la órbita de m es al menos Pm. Hasta t, la rampa del candidato es creciente. Los tres pasos siguientes conservan una pendiente ≥(3/2)ᵗ/8. Después, durante toda la igualación de pesos, las pendientes **de ambos** con respecto a sus semillas son ≥M=(9/8)ᵇ/256. Para el cuarto, al fijar el sector se han consumido a lo sumo cinco pasos después de 3b, y cada uno conserva al menos la mitad. Para el candidato basta (3/2)ᵗ/(8·2^(b+5))≥M.

Escribamos los sitios como P(m+1)+c. En j₀ se tiene |c|≤48 para cada uno. En efecto los términos −5 y −1 anteriores sufren a lo sumo cinco operaciones c↦c/2 o c↦(3c+1)/2. La cantidad sitio/P−(m+1) cambia en cero en cada paso par y en 1/(3P) en cada impar, usando la pendiente **antes** de ese paso. Cuando se igualan los pesos, sea P la pendiente común y n la distancia. Restar las dos cantidades normalizadas da

    n/P ≤ (96+2L/3)/M ≤ (116+4b)/M.

Desde b=140 se tiene M≥32(116+4b). En el borde basta la desigualdad entera 9¹⁴⁰>8192·676·8¹⁴⁰. Para la inducción se usa 9(116+4b)≥8(120+4b). Por tanto P≥32·max(1,n).

En la segunda fase, un bloque que reduce una distancia n≥3 a n′ tiene pendiente común μ igual a 1/2 o 3/4 al final. En ambos casos n′−1≤μ(n−1) y n′≥2. Hasta alcanzar distancia dos, el producto de estas pendientes es ≥1/(n inicial−1). En un prefijo incompleto de dos pasos se conserva al menos la mitad de la pendiente al comienzo del bloque. Al llegar a dos queda un paso para distancia uno y como máximo tres para fusionar. En esos cuatro pasos se conserva al menos 1/16 de la pendiente. Los casos de distancia inicial cero o uno usan directamente la cota P≥32. En todo momento el candidato está a la altura inicial o por encima. Ésta es la comparación que garantiza el encuentro estrictamente antes de D(m).

## Longitud de la palabra y cruce con los filtros

Al igualarse los pesos, n≤P≤2^(j₀+L). Cada tres bloques reducen n−1 al menos a la mitad, pues (3/4)³<1/2. En a lo sumo 3(j₀+L) bloques se alcanza distancia ≤2. Contando dos pasos por bloque y cuatro para terminar, la palabra desde j₀ tiene largo a lo sumo L+6(j₀+L)+4≤60b+244≤21t cuando t≥420. Elegir esa palabra cuesta exactamente un factor 2 por bit en la densidad del sector.

Las condiciones de supervivencia del [inventario a 32](../revision20261209/INVENTARIO_POR_CANDIDATO.md) son compatibles con la construcción. Para t≥32 los 32 primeros pasos son impares. Desde el séptimo sitio de esa rampa, cualquier alumno menor con hasta siete impares queda estrictamente por debajo del sitio, aun si se aplican todos sus impares sin pasos pares. En los pasos 0 a 6 rige el mismo cómputo del [cotejo del día 10](REVISION_DE_RUTAS.md), que conserva 10 484 restos módulo 3⁹ después de la criba directa. Los filtros triangulares hasta 32 están cubiertos por el inventario citado. En el paso 20 sólo la palabra de veinte impares puede igualar el peso del candidato y es inyectiva. Por el teorema chino, cruzar la clase construida con esos 10 484 restos conserva la misma proporción binaria dentro de los supervivientes del sector.

## Incluso después de prescribir una parte creciente de la trayectoria

Para t≥960 se pueden fijar **arbitrariamente** h=⌊t/96⌋ bits adicionales del sector. Cada una de esas 2ʰ clases tiene una extensión que realiza la visita antes del descenso, aún dentro de 21t bits contados desde j₀. En efecto h=⌊b/32⌋. Al empezar en j₀+h, la ventaja cambia en a lo sumo h y sigue siendo positiva. Las pendientes durante la primera fase admiten la cota M/4ʰ. Un factor 2ʰ cubre los pasos prescritos y otro cubre el posible aumento de la ventaja. Los aditivos al empezar la construcción tienen módulo ≤49(3/2)ʰ. Con L≤6(b+5+h), para la seguridad de altura basta por tanto

    (9/8)ᵇ ≥ 8192 (118+4b+4h) 6ʰ.

Se cumple porque (9/8)¹⁶>6 y b−16h≥⌊b/2⌋. Si v=⌊b/2⌋≥160, entonces 118+4b+4h≤123+10v. La comparación 9¹⁶⁰>8192·1723·8¹⁶⁰ da el borde y 9(123+10v)≥8(133+10v) permite inducir. El número de bits desde j₀ queda acotado por 60b+244+49h≤21t. Todo prefijo fijo acaba estando incluido en este rango. La estimación de altura también cubre los h pasos prescritos antes de iniciar el algoritmo.

Al sumar las clases disjuntas, la probabilidad del cuarto es ≥2^(h−21t). Se puede partir también de los [prefijos de ocho pasos](../revision20261209/ALUMNO_MENOS_TRES.md) donde los tres primeros ya alcanzaron al candidato. Si α vale 19/256 o 9/256 según el signo, al menos α·2^(h−21t) del sector recibe **a los cuatro** antes del descenso. Los tres primeros tienen margen hasta el paso t+11. También existen prefijos donde ninguno de esos tres ha llegado al acabar los h pasos, por ejemplo haciendo par cada salida de su sitio común X en el par (X,9X±1). Ese prefijo conserva la ventaja inicial del candidato o la aumenta. La construcción del cuarto sigue funcionando desde allí. Establecer si los tres van a llegar entre esa fecha y el descenso es una pregunta distinta.

## Dos sectores donde llega sólo el cuarto a t=512

Se eligen en el constructor (h, resto previo)=(3,6) en el sector 3 y (2,1) en el sector 7. Aquí el resto previo fija los h bits libres de (u−u₀)/8 después del sector, con u₀ el representante positivo menor que ocho. Una vez reunidos el cuarto y el candidato en el paso j, se añade la palabra de divisiones pares hasta el primer cruce de la pendiente por debajo de uno. En la clase resultante los tres primeros tienen otro peso en el paso anterior a D. La persistencia de una fusión y la determinación de todos los prefijos por los D bits excluyen cualquier visita equilibrada de esos tres antes de D. El cotejo del primer representante y de las pendientes verifica el paso del descenso en la clase completa. Las visitas desequilibradas con cualquier reloj del visitante tienen densidad cero en cada una de estas progresiones fijas por el [lema de visitas tardías](../revision20261209/RADIO_ANTES_DEL_DESCENSO.md#por-qué-basta-comparar-al-mismo-paso).

| Sector | Cita del cuarto | Primer descenso | Probabilidad inferior de que sólo llegue el cuarto entre esos cuatro |
|---:|---:|---:|---:|
| 3 (+) | 1288 | 1316 | 2⁻⁸⁰¹ |
| 7 (−) | 1264 | 1291 | 2⁻⁷⁷⁶ |

Los exponentes son D−515. Las cotas siguen valiendo al condicionar a los supervivientes del inventario dentro del sector. Para obtener además enteros individuales, se tomó en cada caso el primer representante de la clase construida que es 0 módulo 3⁹. Sus tamaños son 1330 y 1304 bits. Los tres primeros vecinos repiten el valor 2 en los pasos 7797 y 7881 respectivamente sin visitar ningún sitio del candidato anterior a su descenso. El cuarto llega directamente a la cita indicada. La [construcción que excluye al trío](EXCLUSION_DEL_TRIO.md) resuelve la exclusividad para cada longitud suficientemente grande.

## Reproducción

El [constructor](construir_visita_cuarto.py) elige los bits por congruencias y después recorre las dos órbitas físicas desde la semilla en dos representantes. Por ejemplo, con `--rampas 420 421 422 512` cubre los tres residuos de t módulo tres y el plazo del manuscrito. A t=512, comenzando directamente en el sector, los encuentros llegan en los pasos 1252 y 1209, con 806 y 779 impares respectivamente. Son fechas de palabras construidas. La cota de 21t es una garantía para todos los t del teorema.

El [control por el mapa clásico](cotejar_visita_construida.py) con `--desde 3 --hasta 419` cubre cada una de las 417 longitudes anteriores al umbral analítico en ambos sectores. Para 95 pares de longitud y sector se usan [prefijos adicionales](prefijos_cortos.csv). Las cuatro columnas tras el sector fijan h bits de (u−u₀)/8 y, después, un resto de la imagen del candidato en el paso t+3+h. A partir de t=64 basta el constructor desde el sector. El verificador obtiene las palabras y comprueba sus 21t bits de presupuesto, las dos cuentas impares y todas las pendientes por iteración independiente. Junto con la prueba desde t=420 se cubren **todas las longitudes t≥3**. El mismo comando reconstruye ambos ejemplos exclusivos de t=512 y comprueba sus relojes sin tope hasta repetición efectiva.

[Lean 4.32.2](VicunasVisitaConstruida.lean) verifica las tres identidades afines de la igualación, los dos bloques impares de contracción, el cierre en distancia uno, el margen desde b=140 y las comparaciones enteras de borde del prefijo prescrito. Las seis consultas de axiomas devuelven subconjuntos de `propext, Classical.choice, Quot.sound`. El control global de altura durante el algoritmo, el ensamblaje y las afirmaciones de densidad tienen prueba escrita. [Evidencia reproducida](evidencia_visita_construida.txt).
