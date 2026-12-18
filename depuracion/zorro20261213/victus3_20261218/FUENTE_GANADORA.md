# Ratón y Vicuñas · De qué padre viene la fuente que gana en el árbol inverso

18 de diciembre de 2026 · [Máximo ternario](../MAXIMO_TERNARIO.md) · [Inclinación](INCLINACION.md) · [Chequeo independiente](CONTROL_ALTURAS.md#palabras-cortas)

## 1. Orientación y desempate

Usar T en positivos con mitad en par y (3x+1)/2 en impar, prolongado tras 1. Letras P e I. Desde z∈ℤ₃ invertir por 2z o (2z−1)/3 cuando sea legal. Para cada palabra, con h letras y w impares, escribir hacia delante

    z=G(x+Q),     G=3ʷ/2ʰ,     Q=e/3ʷ.

La legalidad define un cilindro de raíz z de medida 3^(−w) bajo Haar π. Denotar por M(z) el mayor G de todas las inversiones, incluida la vacía. Es finito y se alcanza casi seguramente, pues sólo hay finitísimas legales con G≥1 por la primera esperanza de [Cilindros, §4](CILINDROS.md#4-todos-los-largos-y-cualquier-última-letra). En empate se elige **Q mayor**, es decir el origen menor a igual precio. Las potencias fijan h,w y el numerador fija la palabra. Se escribe L(z) para la longitud ganadora.

Se marca la **fuente**. Se usa su resto ternario completo ξ=z/M−Q, y la palabra ganadora leída desde la fuente hacia z. Para la marca a módulo 589824 se leen los primeros 16 bits de esa palabra y ξ módulo 9. Los bits de paridad determinan la clase de la fuente módulo 2¹⁶. A ganancia grande el largo alcanza para leerlos. La [ley previa de Vicuñas](../../revision20261210/COLA_EXACTA_GANANCIA.md) trata el prefijo leído en la dirección opuesta.

Denotar por P★ la ley en que, **desde la fecha cero**, se elige ξ uniforme en ℤ₃ y bits independientes de ξ y entre sí con probabilidad impar 3/4. En cada paso actualizar ξ por la letra formal del mapa. Escribir ξᵢ para las coordenadas sucesivas, Gᵢ para los precios acumulados y Sᵢ=ln Gᵢ. Se usa el ensayo afín sin plazo de visitante de [Inclinación](INCLINACION.md#1-dos-leyes-distintas), ahora sin prefijar el padre. Se permite una visita desde fecha cero. Se escriben J para la primera fecha de visita y A={J=∞}.

La masa de la clase Bₐ del padre a, si su prefijo tiene w impares, es 3ʷ/(9·4¹⁶). Condicionada a esa clase se recupera la ley de Inclinación. En particular

    P★(A ∩ Bₐ) = 3ʷ pₐ/(9·4¹⁶) > 0                                     (1)

en los 6800. Fuera de ellos la masa en A es cero. En efecto, el [conteo finito de precios y lados](CLASES.md) proporciona una mejora de precio o una mejora a ambos lados en las demás clases. El transporte de la terna hasta coincidencia respeta las razones de precios según la [prueba de Permanencia](PERMANENCIA.md). La única posible demora infinita de la terna requiere todos los bits restantes impares, de probabilidad cero. Una decisión de pendiente en un prefijo finito pasa al ensayo afín por realización de las progresiones.

## 2. La identidad sin aproximar

Para h fijo, dadas las letras U del origen, ξ_h es uniforme en el cilindro de la inversión U leída al revés. Ser ésa la ganadora es exactamente J>h. En efecto cualquier palabra competidora da un origen positivo para entradas suficientemente grandes dentro de la progresión legal. Es menor si su precio es mayor o, a igualdad, si su Q es mayor. La visita al centro se conserva al avanzar. Así, para cualquier función acotada f de los h bits de la fuente y de todos sus restos ternarios,

    E★[1_{J>h} f(U,ξ) 1_{ξ_h∈E}]
      = ∫_{E∩{L=h}} M(z)² f(palabra ganadora hacia delante, ξ(z)) dπ(z).  (2)

El factor es (3ʷ/4ʰ)3ʷ=G_h². Los argumentos con cilindros se extienden a restos completos por medida. A reloj de visitante limitado a H se tiene lo mismo con el ganador entre largos ≤H, para h≤H, ensayando la visita **sólo al sitio h** con ese límite. La [comparación por dos vías](evidencia/cilindros.txt) usa esta variante.

## 3. Límite de las marcas

Sean μ=(3/4)ln 3−ln 2>0, x=ln K y m=m(K)≥16 entero tal que

    (x/μ−m)/√x → +∞.

Para M>K leer los primeros m bits de la fuente y todos sus restos ternarios. Si L<m se puede dar una marca especial. **La ley de estas marcas multiplicada por K²π(M>K) converge en variación total a la proyección de P★ restringida a A, dividida por 2μ**, entendiendo que en cada K se comparan sobre el mismo conjunto de marcas. En particular,

    lim K²π(M>K, fuente en a) = 3ʷ pₐ/(9·4¹⁶·2μ),
    lim K²π(M>K) = P★(A)/(2μ).                                          (3)

La primera fórmula vale en los 6800, con límite cero en el resto. Al normalizar por la segunda se obtiene el reparto de la cola entre padres. Este cálculo no asume una distribución uniforme entre los 6800.

**Demostración.** Poner f(u)=exp(−2u)1_{u>0} y

    V_x=Σ_{h≥0} f(S_h−x).

Las normas de V_x en L² son uniformemente acotadas por ocupación de franjas de ancho uno, como en [Cilindros, §2](CILINDROS.md#2-multiplicidad-del-primer-cruce-ascendente). La [renovación con fecha](../../revision20261210/COLA_EXACTA_GANANCIA.md) aplicada al intervalo completo y a f reflejada da E★V_x→1/(2μ). No se está parando sólo al primer cruce.

Por (2), para cualquier prueba de marca de módulo ≤1, la masa escalada es la suma de las esperanzas con pesos f(S_h−x) 1_{J>h}. Quitar h<m cuesta o(1) uniformemente. En efecto, para que alguna de esas fechas contribuya debe darse una desviación centrada de al menos x−μm en un máximo de m sumas. La desigualdad maximal cuadrática y después Cauchy con V_x bastan. Esto incluye el caso de marca especial.

Tomar j=max(m,⌊√x⌋). Se puede quitar del mismo modo h<j. Para h≥j se sustituye J>h por J>j a coste ≤∥V_x∥₂ P★(j<J<∞)^(1/2)=o(1). La marca y ese test ya son conocidos con los primeros j bits y todos los trits. Condicionando en ellos, la esperanza de la suma de los pesos restantes es E★ V_{x−S_j} con un paseo nuevo. El argumento x−S_j tiende a infinito en probabilidad y esas esperanzas están acotadas. Por tanto se puede sustituir por 1/(2μ) con error L¹ tendente a cero. Reemplazar J>j por A en el término final cuesta o(1) por continuidad de la probabilidad. Todas las pérdidas son uniformes en la prueba de marca, lo que da la afirmación.

El mismo argumento permite cualquier prueba fija medible de los **bits infinitos** si se completan los que faltan mediante bits frescos inclinados. En (2) se integran las continuaciones independientes. La suma completa difiere en L¹ del peso V_x 1_A en o(1), y se aproxima la prueba en L² por funciones de un número fijo de bits y los trits. Para todos los bits simultáneos no se afirma convergencia en variación total.

## 4. Relación con las alturas

Dividiendo (1) por el factor de cambio de ley se obtiene otra expresión del [coeficiente de altura](ALTURAS.md) por padre,

    Λ pₐ c★ = 589824 · 2μ · c★ · lim K² π(M>K, fuente en a).

Las dos estadísticas observan extremos diferentes de una misma palabra. Una clasifica los orígenes por su altura antes de una reunión y otra clasifica los destinos por el precio de su mejor inversa. La masa anterior corresponde al ensayo en residuos. Un mínimo de clase entre los enteros requiere todavía una trayectoria física de longitud ilimitada.
