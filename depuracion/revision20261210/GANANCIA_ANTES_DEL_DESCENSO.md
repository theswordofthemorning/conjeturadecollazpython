# Vicuñas. El primer puesto por ganancia hasta 4097 impares

En el atajo positivo T, una salida impar lleva z a (3z+1)/2 y una par a z/2. Una llegada de h pasos y r salidas impares tiene ganancia 3ʳ/2ʰ. Se incluye el paso cero. Se admiten dos orígenes positivos a<b que visitan el mismo entero y, cada uno antes de caer estrictamente bajo su propio origen. Se toman sus primeras llegadas a y.

**Si las dos llegadas llevan a lo sumo 4097 salidas impares cada una, la ganancia desde a es mayor o igual que la ganancia desde b.** Vale para todo y y para todos los relojes. También vale sin limitar el número de impares ni el destino cuando a≤31 284 487. La primera afirmación combina una reducción escrita a un intervalo de orígenes con un censo entero exhaustivo de ese intervalo. La segunda es el contenido directo del censo.

Por tanto, para **cada blanco y≥1 y cada presupuesto entero 0≤s≤4097**, el menor origen que alcanza y con ≤s impares es exactamente el menor origen que realiza la máxima ganancia con ese presupuesto. Ambos llegan por primera vez antes de caer bajo sí mismos. Para el mínimo, una caída anterior daría un origen menor con menos o igual número de impares. Para el máximo, la ganancia del prefijo hasta la caída es estrictamente menor que uno, y el sufijo desde el origen menor la mejoraría. Una vuelta al blanco multiplica la ganancia por menos de uno. La maximización existe por el competidor de reloj cero. En particular, una discrepancia de primer puesto **sin presupuesto** exigiría a>31 284 487 y más de 4097 impares en al menos una de las dos llegadas. Para los puestos siguientes se conocen [ejemplos de discrepancia](MINIMA_FISICA_Y_GANANCIA.md).

## Reducción uniforme a orígenes finitos

Sea Gₐ la ganancia de la primera llegada desde a. En cualquier prefijo de esa llegada el cociente entre el estado físico y la ganancia es

    y/Gₐ = a · ∏ (1+1/(3z)),

donde z recorre los sitios de salida impares. Es no decreciente a lo largo del camino. Como z≥a, su valor es ≤a(1+1/(3a))ˢ si se gastan a lo sumo s impares. Siempre y/Gᵦ≥b. Si Gᵦ>Gₐ, la [separación exacta de ganancias](ANTEPASADAS_ORDENADAS.md) da Gᵦ≥(1+gₛ)Gₐ. Luego a(1+gₛ)<(1+gₛ)b≤y/Gₐ.

Si 3a>s, se usa (1−sx)(1+x)ˢ≤1 para x=1/(3a). Para x≥0 la desigualdad resulta por inducción, pues el producto a grado j+1 es el de grado j menos (j+1)x²(1+x)ʲ. Al multiplicar las cotas anteriores se obtiene 3agₛ<s(1+gₛ). Si 3a≤s se cumple la misma desigualdad directamente. Por tanto basta revisar

    a ≤ ⌊s(1+1/gₛ)/3⌋.

Para s=4097 se calcula gₛ mediante los cocientes entre 3ᵈ y sus dos potencias de dos contiguas para 1≤d≤4097, incluyendo también la razón 2 entre ganancias de igual peso. La cota entera es **31 284 487**. El mismo intervalo cubre todos los grados menores por monotonía. El grado cero se decide sólo con divisiones. Se usan enteros y fracciones exactos; este certificado a grado fijo prescinde de cualquier cota de formas logarítmicas.

## Censo sin techo de destino

Para cada a del intervalo se recorre su órbita mientras permanezca ≥a, hasta la primera caída o repetición. Si a es par sólo se alcanza y=a antes de caer, y todo b>a que llegue al mismo y tiene ganancia ≤a/b<1. Sea un sitio y del recorrido impar, con reloj h, peso r y ganancia Gₐ. Un inversor estricto tendría que satisfacer

    a < b ≤ ⌈y/Gₐ⌉−1 = ⌊(y·2ʰ−1)/3ʳ⌋.

Cuando el extremo superior excede a se conservan los datos del sitio. El extremo es no decreciente a lo largo del recorrido. Basta seguir, hasta sus propias caídas o repeticiones, todos los b entre a+1 y el mayor de esos extremos. Se tratan incluso los b que sobrepasen el último origen menor del censo.

El primer método recorrió **3 786 513 parejas candidatas**. La mayor distancia b−a que hubo que examinar fue 9 y el mayor número de impares en los recorridos de los orígenes menores fue 188. No hubo inversión estricta. Los tres números describen este intervalo finito. La cota de origen es lo que permite pasar al enunciado para cualquier destino.

El segundo método avanza una sola vez por origen. En un prefijo escribe z=(3ʳn+C)/2ʰ. Una salida impar cambia C a 3C+2ʰ y una par conserva C. Así z/G=n+C/3ʳ. Cada visita desde a deja una consulta en su destino, que caduca en el origen ⌈a+C/3ʳ⌉. Una llegada desde b mientras la consulta sigue abierta decide la desigualdad por productos cruzados de los aditivos. En todo el intervalo hubo 32 encuentros con la consulta aún abierta; el comparador confirmó el orden en los 32. Hasta el origen 8192 se contrasta también con agrupación directa por destino y fracciones. Los dos métodos reservan el reloj cero y cortan al primer estado repetido. [Programa](cotejar_ganancia_antes_del_descenso.py) y [reproducción de los dos recorridos](evidencia_ganancia_antes_del_descenso.txt).

[Lean](VicunasGananciaAntesDelDescenso.lean) demuestra la desigualdad de Bernoulli utilizada, el descarte racional del origen y la equivalencia del comparador por aditivos. Se comprobó la lista de axiomas. El censo de 31 284 487 orígenes se ejecuta en Python; la reducción de las órbitas al censo tiene prueba escrita.

## Aplicación a la cobertura

En las dos progresiones de rampas con t=2048 y 4096, la palabra del candidato es la única de máxima ganancia con presupuesto t+1 en el último sitio anterior al descenso. El resultado de esta ficha también da que el candidato es allí el menor origen con ese presupuesto. Una visita anterior de menor coste impar o del mismo coste se propagaría hasta ese último sitio. Se recupera así la obstrucción individual para todos los relojes, por un camino independiente de la cota de tamaño particular de esas progresiones. La ausencia de visitas a **mayor** coste sigue cubierta en la proporción documentada en la [ficha de cobertura](COBERTURA_DE_VISITAS.md).
