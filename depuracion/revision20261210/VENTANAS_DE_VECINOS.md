# Vicuñas. Todos los vecinos de un radio creciente en una misma ventana de enteros

Fíjese C>1 y elíjase uniformemente m=8ᵇu−5 en [Y,CY), con 3≤b≤(log₂ Y)/500. Sea R=⌊Y^(1/32)⌋. Anote el primer descenso D y, para **cada** 1≤d≤R, el primer sitio del candidato anterior a D al que llega m−d, permitiendo cualquier reloj del visitante. Se escribe ∞ si falta visita. La ley conjunta de todo ese registro dista en variación total a lo sumo

    O_C(Y^(−1/20000))

de la ley diádica equilibrada de la misma rampa. En ésta, u es uniforme en clases binarias, D se decide por el primer cruce de pendiente por debajo de uno y cada vecino debe igualar el valor afín y el peso en el mismo paso. En una clase de paridad se entiende por igualdad afín la identidad en la variable libre. La cota vale para todo el vector, incluso si el suceso por observar depende de los otros vecinos. En cada Y los parámetros b,R son enteros fijos al definir la segunda ley.

Así, si b crece dentro de ese rango, las siete probabilidades de los [doce vecinos](DOCE_VECINOS_ANTES_DEL_DESCENSO.md) siguen siendo de orden 1/√b en la ventana ordinaria; bajo Leen conservan los mismos siete coeficientes. La ley de [posición y anchura de los exponentes](POSICION_EN_EL_INTERVALO.md) también se traslada: todos los desplazamientos 2ᵉ−5, 3≤e≤3b, caben en R. El error de variación total sigue siendo despreciable tras multiplicar por cualquier potencia fija de b. El resultado trata todos los enteros de la progresión dentro de la ventana.

## Cuánto prefijo hace falta

Póngase N=⌊log₂Y⌋, H=⌊N/200⌋, J=3b+H y L=⌊3N/5⌋. Como 500b≤N, se tiene H≥2b y J≤L para N suficientemente grande. Para k≤J vale 2ᵏTᵏ(m)=3^s m+B con 0≤B≤3ᵏ−2ᵏ. Si la pendiente es menor que uno, el descenso ya se detecta por su signo entero tan pronto como m>3ᴶ. Si es mayor, la altura está por encima de m; sólo la fecha cero da identidad. Por tanto se puede comparar exactamente el primer descenso físico con ese cruce hasta J. A fecha 3b el candidato llega a 9ᵇu−5 con pendiente (9/8)ᵇ.

En H pasos adicionales sus bits son marginalmente independientes y justos en la ley diádica. Seguir sin cruce exige, a fecha H, al menos 3H/40 impares por encima de H/2. En efecto (32/27)²⁰>3³ y H≥2b. Hoeffding acota esta probabilidad por exp(−9H/800). La ley del residuo de u módulo 2ᴴ en la ventana tiene distancia de variación total O_C(2^(3b+H)/Y) de la uniforme, al contar representantes por clase. Hasta J todos los prefijos del candidato y de los R vecinos son funciones de ese **mismo** residuo. Para peso y sitio iguales, el coeficiente de m se cancela y la cita queda decidida por el prefijo. Se acoplan así simultáneamente los registros truncados.

## Quitar el tope del reloj del visitante

En una cita con i≤L pasos del vecino y j≤J del candidato, si las pendientes difieren, la [comparación entera](../revision20261209/RADIO_ANTES_DEL_DESCENSO.md#por-qué-basta-comparar-al-mismo-paso) obliga a m≤(d+2)3^max(i,j). Para todo d≤R el miembro derecho es menor que Y para Y grande, pues 3⁹⁶<2¹⁵⁵ implica 1/32+(3/5)log₂3<1. Si coinciden las pendientes, se tiene i=j e igual peso. Una cita corta se reconoce por ello en el registro diádico.

Si cualquier visitante llega con i≥L a un sitio j≤J, puede seguir hasta el sitio final Tᴶ(m), al que así llega en al menos L pasos. Tanto el origen como el blanco pertenecen al intervalo entero [1,U] con U=O_C(Y(9/8)ᵇ(3/2)ᴴ), por la rampa y la cota superior de cada paso tras ella. En particular 2ᴸ≤U. La [imagen pequeña](../revision20261209/VISITAS_SIN_TOPE.md#cuántos-puntos-pueden-recibir-visitas-tardías) deja a lo sumo (L+1)[C₀U qᴸ+(3/2)ᴸ+1] posibles blancos con q=981/1000. Un blanco tiene a lo sumo 2ᴴ preimágenes entre nuestros candidatos: el sitio de corte es inyectivo en u y quedan H pasos, cada uno con a lo sumo dos padres. La población observada tiene orden Y/8ᵇ. Así la fracción con alguna de esas visitas tardías es

    O_C((L+1)[9ᵇ 3ᴴ qᴸ + 2ᴶ ((3/2)ᴸ+1)/Y]).

Aquí se han permitido todos los orígenes menores a la vez para el reloj tardío. No aparece factor R ni factor J. Por enteros, 3⁹ q⁶⁰⁰<1/2. Por tanto el primer término entre corchetes es O(2^(−N/1000)) y el segundo O(2^(−0,38N)), ya que (3/2)ᴸ≤2ᴸ. La cola del descenso es O(exp(−9N/160000)). Estas tres estimaciones y el acoplamiento de residuos dan la cota afirmada; 9/160000>(ln 2)/20000. Se compara el registro completo con el truncado descartando el suceso D>J en ambas leyes. En particular se admiten también órbitas individuales con D infinito en la población física.

Los cuatro márgenes enteros de la comparación de relojes y potencias se verifican en [Lean](CigarrasDistancias.lean). La estimación de imagen y el paso a la ley conjunta tienen prueba escrita.

[Cotejo de fronteras y de prefijos en ventanas finitas](cotejar_ventanas_vecinos.py) · [Evidencia](evidencia_ventanas_vecinos.txt).
