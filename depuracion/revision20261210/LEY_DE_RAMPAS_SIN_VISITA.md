# Vicuñas. Error uniforme al contar palabras completas de descenso sin visita

Sea m≥2 en el atajo positivo. Consideramos los m que tienen primer descenso finito D y evitan todas las visitas de menores antes de D. Su marca w(m) es la palabra de paridades de las primeras D−1 salidas. La última salida, la del descenso, es siempre par. Incluimos la palabra vacía cuando D=1. Sea W cualquier conjunto de palabras finitas, J≥0 y u una clase módulo 3ᴶ. Denote por N(X,W,J,u) el número de tales m≤X con w(m)∈W y m≡u mod 3ᴶ.

Existe una densidad d(W,J,u) dada por la integral de abajo. Más aún, con δ=H₂(log₃2)=0,9499555271…,

    sup_{W,J,u} |N(X,W,J,u) − X d(W,J,u)| = o(X^δ/√log X).

El error es absoluto y el supremo permite variar las tres marcas con X. Para una clase ternaria rarísima, dividir por su propia población puede eliminar todo el ahorro. Para J fijo se obtiene también una tasa para la distribución conjunta de la palabra y del residuo en variación total, sumando sobre los 3ᴶ restos. El umbral de la o pequeña es inefectivo en esta deducción.

Con W el conjunto de todas las palabras y J=0 se recupera la densidad de descenso sin visita anterior. Weaver 177, teorema 5, obtiene la ley límite por tiempos de descenso y calcula el intervalo [0,4837662988, 0,4946313229] para esa densidad. Aquí se cuantifica el error de la muestra entera, se conserva la palabra completa y se permite una condición sobre el origen ternario. [Weaver, teorema 5](https://rstation.ai/problems/collatz/papers/177/v1)

## Medida ternaria y etiqueta del origen

En Z₃ use probabilidad de Haar π. A cada raíz z asocie su máxima ganancia ilimitada M, y entre los empates la palabra con mayor aditivo B en la identidad 2ʰy=3ʳm+B. La ganancia determina h y r por factorización única. A igual h,r la elección de B equivale al menor origen. La paridad se recupera del residuo inicial módulo 2ʰ. Casi seguramente el máximo se alcanza y la palabra se estabiliza. Con s impares las mismas definiciones dan Mₛ,wₛ. A nivel s la elección depende sólo de z mod 3ˢ. Si Mₛ=Mₛ₋₁ entonces la palabra elegida es exactamente la anterior: una palabra nueva de grado s no puede empatar con una ganancia de grado menor.

Para una palabra legal w=(h,r,B), el origen ternario n_w(z)=(2ʰz−B)/3ʳ pertenece a Z₃. La densidad anunciada es

    d(W,J,u) = (1/2) ∫ M · 1_{M<2} · 1_{w∈W} · 1_{n_w(z)≡u mod 3ᴶ} dπ(z).

El factor 1/2 selecciona el penúltimo y par y el factor M traduce m≤X a y≤XM para la parte lineal. La fórmula mantiene los empates por aditivo antes de leer w o su residuo.

## Error al pasar de los enteros a sus palabras

Fije S=⌊log₃(2X)⌋, un solo presupuesto para todos los destinos de esta muestra. Para y par defina Fₛ como el recuento de los y que satisfacen Mₛ<2, wₛ∈W, n_{wₛ}(y)≡u y 0<y≤X Mₛ. En particular y≤2X.

El número de y≤2X donde a(y)≠a_S(y) es o(X^δ/√log X) porque S≥⌊log₃y⌋ y se aplica la [cota crítica del presupuesto verdadero](PRESUPUESTO_DE_LAS_ANTEPASADAS.md). En los restantes se usa la [biyección del penúltimo](UMBRAL_DOS_EN_EL_PENULTIMO.md). Para y>C(S+1)¹⁵, si M_S<2 la separación de Rhin implica 3yg_S>2S(1+g_S), por lo que a_S>y/2 y w_S es su primera llegada, incluido el desempate. Si M_S≥2, se tiene a_S≤y/2. El descarte de los y pequeños cuesta O((S+1)¹⁵). Esta separación por tamaño es necesaria porque S puede superar la longitud en bits de un y pequeño.

La diferencia entre a_S≤X y y≤X M_S cuesta O((S+1)²) por la banda de anchura S/3 y el único reloj por peso en [1,2). Cada y erróneo aporta como máximo una unidad a cada cuenta con sus marcas. En consecuencia N(X,W,J,u)=F_S+o(X^δ/√log X), con error independiente de las marcas.

## Error al contar las clases de cambio

Sea dₛ la integral anterior con el ganador de presupuesto s. En la clase z≡c mod 3ˢ se escribe el destino par positivo como y=y₀+2·3ˢl, l≥0, con primer representante y₀. Para una palabra congelada de peso r≤s su origen es n₀+2^(h+1)3^(s−r)l. Una congruencia n≡u mod 3ᴶ selecciona una sola progresión de índices l o el conjunto vacío, cualquiera que sea J. El recuento hasta XG para esa progresión difiere de su longitud teórica por a lo sumo uno. Esa longitud teórica es exactamente la contribución a Xdₛ por CRT y por la medida uniforme de los restos. La misma propiedad vale para la palabra de cualquier grado anterior en esa clase.

Al restar Fₛ−Fₛ₋₁ y X(dₛ−dₛ₋₁) sólo quedan las clases nuevas en las que cambia la palabra. Cada clase que cambia cuesta a lo sumo dos unidades de error, incluso si la marca W acepta una palabra y rechaza la otra. Si Nₛ es el número de estas clases módulo 3ˢ, se obtiene

    |F_S−Xd_S| ≤ 1 + 2 Σ_{s=1}^S Nₛ.

La [ley del primer presupuesto](PRESUPUESTO_DE_LAS_ANTEPASADAS.md) da π(M∞>Mₛ)=p₁(s)=O(βˢ/(s+1)^(3/2)), con β=3^(δ−1). Como un cambio de palabra requiere Mₛ>Mₛ₋₁, se tiene Nₛ≤3ˢp₁(s−1). La suma es O((3β)^S/(S+1)^(3/2)), por crecimiento geométrico. Por otra parte, las dos integrales final y truncada sólo pueden diferir en {M∞>M_S}. Sus integrandos, con el factor 1/2, están entre cero y uno. Luego X|d−d_S|≤X p₁(S). Al presupuesto elegido, los dos errores de este párrafo son O(X^δ/(log X)^(3/2)), más pequeños que la cota física. Esto concluye la prueba uniforme. En particular el coste aritmético de imponer una clase sobre el origen no lleva un factor 3ᴶ.

## Aplicación a la rampa de unos

Para cada elección fija de marcas, la positividad equivale a la existencia de un solo [entero con el ganador y la clase requeridos](ANCLAS_ENTERAS_DE_VISITA.md). Esto permite obtener certificados físicos de densidad positiva.

Elija W formado por las palabras que empiezan por K impares y u=0 módulo 3ᴶ. Se obtiene una sola fórmula para la densidad de los m≡−1 mod 2ᴷ con 3ᴶ∣m que alcanzan su descenso sin visita previa a ningún reloj. Las palabras con esta rampa tienen D>K, por lo que no se pierde un prefijo al omitir el último paso par. Para K y J fijos, demostrar positividad de la integral prueba la existencia de esos m y su densidad positiva. La tasa controla el error incluso si K,J crecen, pero por sí sola no establece que la integral sea positiva para cada K,J.

Se calcularon las clases de los primeros ocho trits y se verificó que toda modificación efectiva de palabra aumenta la ganancia. Para X=8192 y filtros de rampa 0, 1 o 3, se cotejó el recuento por progresiones con la enumeración de todos los destinos pares usando restos de 0, 1, 4 y 16 trits. La masa a grado ocho es una aproximación truncada. La tasa asintótica y el control uniforme de marcas tienen prueba escrita. [Código](cotejar_ley_de_rampas_sin_visita.py) y [evidencia](evidencia_ley_de_rampas_sin_visita.txt).
