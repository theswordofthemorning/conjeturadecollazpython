# Camaleonas · Qué revela el orden de los impares

[Mitades y los tres niveles](MITADES_CAMALEONAS.md) · [Prueba de los cortes](RangosCamaleonas.lean) · [Separación](SeparacionRangos.lean) · [Intervalos](IntervalosRangos.lean) · [Control](control_rangos_camaleonas.py) · [Resultados](evidencia_rangos_camaleonas.txt)

Sean x,y enteros positivos. Usamos T(z)=z/2 para z par y (3z+1)/2 para z impar. Se sigue iterando después de 1. En h pasos leemos las entradas de índices 0,…,h−1. No se supone distribución de los orígenes. Escribimos xₜ=T^t(x) y pₜ=s(t,x) para el número de impares estrictamente anteriores al corte t. Usamos yₜ y qₜ para el otro recorrido.

Se escribe 0 en un par y se numeran los impares desde 1, por separado en cada recorrido. Por ejemplo, 10110 se convierte en 1,0,2,3,0. Una posición difiere cuando las dos marcas son distintas. Así se detecta un impar desplazado aunque los pesos finales sean iguales. Si se emparejan los impares por su ordinal, cada pareja desplazada afecta a dos sitios, cada impar sin pareja a uno y como máximo dos ordinales afectan al mismo sitio. Por ello la cantidad de posiciones distintas está entre el número de ordinales desplazados o ausentes y el doble de ese número.

## Separación

Supongamos que **(xₕ,pₕ) y (yₕ,qₕ) son distintos**. Para D fijo y ε>0 hay una constante c(D,ε)>0 tal que

- si difieren a lo sumo D posiciones, entonces |x−y| ≥ c(D,ε)·2^((1−ε)h),
- si todas las diferencias caben en D intervalos disjuntos de longitud total L, entonces |x−y|·3^(2L) ≥ c(D,ε)·2^((1−ε)h).

Se admite cubrir posiciones iguales. Los intervalos son de índices consecutivos, incluyen el extremo izquierdo y excluyen el derecho. Pueden elegirse después de observar ambos recorridos. No se exige que L sea fijo. Sin diferencias se recupera directamente 2^h ∣ x−y. Con D fijo y L=o(h) se conserva el exponente 1 en el límite.

Hay dos bordes importantes. El 4 y el 5 empiezan por 001 y 100. Llegan a 2 en tres pasos con un impar cada uno. Desde ahí sólo habrá habido dos diferencias aunque h siga creciendo. Es necesario excluir esa reunión con el mismo peso. En cambio 4 y 1 llegan a 2 en un paso con pesos distintos. Difieren en una sola paridad para siempre, pero las marcas difieren en diez sitios de los primeros veinte. Usar sólo la distancia de Hamming invalidaría el resultado.

## Por qué no se anulan los cortes

Para 0≤t≤h sea

    Sₜ = 2^t (3^(h−pₜ) xₜ − 3^(h−qₜ) yₜ).

Después del primer paso impar el valor es una unidad módulo 3 y lo sigue siendo. Si pₜ>qₜ y Sₜ=0, entonces xₜ=3^(pₜ−qₜ)yₜ es múltiplo de 3 pese a que pₜ>0. La otra desigualdad se descarta igual. Si los pesos son iguales, la anulación exigiría xₜ=yₜ y ambos datos seguirían iguales hasta h. Así, todo Sₜ es distinto de cero y divisible por 2^t, aun si algún origen era múltiplo de 3.

Con bₜ=xₜ mod 2 y cₜ=yₜ mod 2,

    Sₜ₊₁ − Sₜ = 2^t (3^(h−pₜ₊₁) bₜ − 3^(h−qₜ₊₁) cₜ).

Si coinciden las marcas, ambos sumandos se cancelan. Partimos de 3^h(x−y) y añadimos los dos términos con signo sólo donde difieren las marcas. Si el primero anulara el prefijo, se antepone el segundo, que tiene signo opuesto al primero o es cero. El prefijo intermedio sigue siendo múltiplo de 2^t. El producto de los máximos entre 1 y el valor absoluto de cada coeficiente, quitadas las potencias indicadas de 2 y 3, vale |x−y|.

## Cómo agrupar errores consecutivos

En [t,t+ℓ) se puede usar un único par de términos. Para el primer recorrido definimos

    rₓ = 2^ℓ xₜ₊ℓ − 3^(pₜ₊ℓ−pₜ) xₜ,     0 ≤ rₓ ≤ 3^ℓ.

La cota sale de la identidad de T, por inducción en ℓ. En un paso adicional el resto pasa a 3^b rₓ + b·2^ℓ. El máximo se alcanza con todos los bits iguales a uno y es 3^ℓ−2^ℓ. Usando el mismo cálculo para y,

    Sₜ₊ℓ − Sₜ = 2^t (3^(h−pₜ₊ℓ) rₓ − 3^(h−qₜ₊ℓ) rᵧ).

El par cuesta a lo sumo 3^(2ℓ) en el producto de coeficientes. Así hay R=1+2D términos como máximo y el producto P es a lo sumo |x−y|·3^(2L). La construcción inductiva [Cubre](IntervalosRangos.lean) consume una posición igual o un intervalo entero de longitud positiva. Cualquier cobertura por intervalos disjuntos se puede leer de izquierda a derecha con esas dos reglas.

## Dependencia externa y comprobación

Aplicamos el [teorema 2 de Evertse, p. 228, fórmula (14)](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5) en la forma detallada en [el único insumo diofántico](PRECIO_DE_LAS_IMITACIONES.md#el-único-insumo-diofántico). Puede haber subsumas nulas. La [eliminación de cancelaciones](PRECIO_DE_LAS_IMITACIONES.md#cómo-resolver-las-cancelaciones) usa los prefijos anteriores y da para cada entero r≥4R un K≥1 dependiente de R y r con

    2^((r−4R)h) ≤ K^R P^r.

Basta escoger 4R/r≤ε. La existencia de K se justifica por escrito. Lean 4.32.2 comprueba la construcción y la reducción desde [Estimacion](CadenaDeCortes.lean). Para los intervalos se usa [precio_total](PrecioDeCortes.lean) con la lista de expresar_intervalos. La [especialización r=120R](DecimaMitades.lean) se comprueba también en Lean. No se conoce aquí un valor computable de K.

El control independiente recorre los 4096 pares ordenados en [1,64]². En 86 016 cortes, incluidos 0 y 20, hay 6698 saldos nulos y 7744 coincidencias de valor con pesos distintos. Comprueba también los 860 160 subintervalos no vacíos y las fórmulas de los restos. Con el 27, las mitades de sus primeros 70 pasos tienen 25 y 16 impares. Difieren en 21 paridades y en 28 marcas. Ninguna de estas mediciones estima K.
