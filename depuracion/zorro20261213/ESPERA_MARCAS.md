# Ratón, Leonas, Cigarras y Vicuñas · Demoras de marcas distintas y mínimos pequeños

17 de diciembre de 2026 · C181, B172 y A171 · [Detector](DETECTOR_TECHO.md) · [Evidencia](evidencia_espera_marcas.txt)

En positivos usar T(a)=a/2 para a par y (3a+1)/2 para a impar, prolongado tras 1. Fijar el techo entero M≥1 para la red de las cuatro bajadas en ambos sentidos. El evento de índice u se registra en y si y=36u+26 o y=108u+80 y 24u+17>M. La fecha de este evento precede en dos pasos a la visita a 27u+20. Se cuenta desde la fecha cero.

## Cuántas componentes pueden tardar

Tomar W con 9(M+1)≤2·2^W y q con 3^q≤2^W. Sea D(W,q) la [suma de prefijos](LONGITUD_PREFIJOS.md) y b(W)=3W²+W(W+1). Elegir k orígenes bajo M cuyas primeras marcas exteriores existan y tengan índices distintos. Si todos los primeros eventos tardan al menos n+W pasos, entonces

    k n ≤ D(W,q) + k b(W).

En efecto, antes del primer evento no se puede repetir valor. Si coincidieran valores de dos trayectorias antes de sus respectivos eventos, desde ahí tendrían la misma primera marca. Además los primeros n valores de cada una son menores que 2^W por [la cota local](PlazoMarca.lean), ya que se han reservado W pasos sin evento al final de cada tramo.

[TramosDisjuntos](TramosDisjuntos.lean) prueba la desigualdad para k tramos disjuntos de longitud n bajo 2^W. A cada tramo se aplica la cota de longitud antes de sumar los cargos sobre todo el intervalo. Las pérdidas de los extremos sí se pagan k veces. Los cargos interiores se suman una sola vez porque los kn valores son distintos. [EsperaMarcas](EsperaMarcas.lean) verifica la aplicación a los primeros eventos.

## Cuántos mínimos pueden ser pequeños

Sea A(l) la [suma de barreras holgadas](DEMORA_DIADICA.md) para las longitudes de 0 a l. Contar en K los mínimos mayores que 1 de componentes bajo M que sean menores que 2ˡ. Entonces

    M K ≤ M A(l) + 2·4ˡ.

Hay a lo sumo A(l) pendientes tras l fechas. Cada uno de los restantes tuvo una caída y, por minimalidad, antes pasó por encima de M. Para algún i≤l, con rᵢ impares en las primeras i entradas,

    M·2ⁱ < 2ⁱ Tⁱ(x) < 3^(rᵢ)(x+2ⁱ) ≤ 2·2ˡ·3^(rᵢ).

En las palabras de longitud l, el número que cumple b·3^(rᵢ)≥a·2ⁱ en alguna fecha está acotado por b·2ˡ/a para a positivo. Para verlo, detener cada rama del árbol binario la primera vez que lo cumple. Un nodo de profundidad i, peso r y 2^(l−i) hojas representa una masa 2^(l−i)·3^r/2ⁱ. Las masas de sus dos hijos suman la suya. Los nodos detenidos tienen hojas disjuntas y cada hoja cuesta al menos a/b si b>0. La raíz tiene masa 2ˡ. Para b=0 no hay cruces. [MaximoPrefijos](MaximoPrefijos.lean) certifica el reparto con enteros. [MinimosPequenos](MinimosPequenos.lean) concluye tomando a=M y b=2·2ˡ, usando la biyección entre residuos y palabras.

## Mayorantes explícitos

Poner p=log₃ 2, R=12/7 y U(j)=(1+R)^j/R^⌊pj⌋. Se usará

    A(l) ≤ 2(l+1)·2^(19l/20),
    D(W,⌊pW⌋) ≤ 6(W+1)·2^(19W/20).

En efecto, el peso de una palabra de J(j) es al menos ⌊pj⌋. La suma de R elevado al peso sobre todas las palabras de longitud j vale (1+R)^j, luego J(j)≤U(j). Como p>6309/10000 y (19/7)^10000 < 2^9500·(12/7)^6309, se obtiene U(j)≤2·2^(19j/20). Sumar da la primera cota.

En la capa t del árbol de D, cada palabra de longitud W−t con cargo positivo tiene al menos ⌊pW⌋−t unos. Su cargo es como máximo W+1. Omitir la barrera y sumar los pesos da como cota de la capa (W+1)U(W)(R/(1+R))^t. La suma geométrica aporta 1+R<3. Estas dos estimaciones son escritas. [MargenesMarca](MargenesMarca.lean) verifica los comparadores enteros usados aquí y en la [aplicación a excursiones](EXCURSION_MARCAS.md).

## Control

    python3 -B control_espera_marcas.py --techos 1 7 16 17 41 128 1024 65536 262144 --anchos 0 4 8 12 15

El [control](control_espera_marcas.py) construye las componentes y sigue las órbitas de sus mínimos. En M=262144 se observan 10923 primeras marcas distintas, con 43440 valores previos disjuntos y fecha máxima de evento 56. Los recuentos de cruces incluyen todo el intervalo de residuos desde cero. La desigualdad sobre demoras se coteja incluso en escalas donde el término b(W) la vuelve trivial.
