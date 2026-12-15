# Ratón y Leonas · El peso del prefijo y las seis cifras necesarias

15 de diciembre de 2026 · [Esperas antes del descenso](ANTES_DE_BAJAR.md) · [Los 6800 padres](ENLACE_PREVIO.md) · [Evidencia](evidencia_prefijo_en_pie.txt)

**Sea n=r+9·2ʰt una clase que en sus primeros h pasos nunca baja del origen, para todo t≥0. Si w es el número de entradas impares en esos pasos, basta el plazo**

    H = ⌊log₂(3ʷ)⌋ + 6.

**Hay una subprogresión con reducción afín a un menor en H y, para cada K≥0, una subprogresión de ella sin descenso ordinario hasta H+K. La constante seis es óptima para esta afirmación con H≥h.**

Se trabaja en los enteros positivos, r≥1, con T(x)=x/2 si x es par y T(x)=(3x+1)/2 si es impar. El reloj se inicia en cero y continúa tras alcanzar 1. Se usa la fórmula directa F. En una progresión de paso 9·2ᴴ se exige que un menor afín en el mismo parámetro llegue al sitio del origen en H con reloj propio constante. [Adelanto](AntesDeBajar.lean) exige, para cada K, un resto del parámetro módulo 2ᴷ con F ya en H y sin descenso del origen hasta H+K. Cada K puede seleccionar otros enteros.

## Elegir el punto de partida del último tramo

Sea X=Tʰ(n). Al variar t en una unidad, X aumenta en 9·3ʷ. La hipótesis para toda la clase obliga a 3ʷ≥2ʰ. De lo contrario el origen acabaría creciendo más que X. Poner J=⌊log₂(3ʷ)⌋ y j=J−h. Se imponen j pasos pares haciendo X múltiplo de 2ʲ. La pendiente de X en t es impar, por lo que esta congruencia elige una clase completa.

Tras las j mitades queda Z=Tᴶ(n) y el peso sigue en w. Cada prefijo hasta J conserva el origen porque para los pasos añadidos 2 elevado al tiempo es a lo sumo 3ʷ y el término aditivo no es negativo. Ahora

    2ᴶ ≤ 3ʷ < 2^(J+1).

Por ello Z≤2n en toda una cola de la clase elegida. La prueba admite saltar términos iniciales para garantizar este orden. En la cola el coeficiente de Z respecto del nuevo índice sigue siendo 9·3ʷ, impar. Se eligen seis cifras más para obtener Z≡15 módulo 64.

## El mismo sitio visto por dos caminos

Escribir Z=64q+15. Poner m=(Z−1)/2=32q+7. Se tiene 0<m<n porque Z≤2n. La identidad es

    T⁶(64q+15) = 81q+20 = T⁵(32q+7).

El centro lee cuatro impares y dos pares. Sus seis pasos terminan por encima de Z y ninguno baja de Z. El visitante ya queda conectado. Se han usado las mismas cifras del origen para la altura, la paridad y la reunión. El sitio común aumenta en una potencia impar de tres al avanzar una unidad de la progresión final. Por ello puede comenzar con K impares más, como en [la regla de espera](ANTES_DE_BAJAR.md#un-ejemplo-con-diferencia-nueve).

En particular, para un entero concreto basta que algún sitio X=Tʰ(n) satisfaga simultáneamente X≤2n y X≡15 módulo 64 para tener un enlace con un menor. Esta implicación por sí sola no necesita la hipótesis sobre toda la clase. La parte que sí escoge nuevas cifras demuestra existencia en cada prefijo. No demuestra que cada origen llegue a leerlas.

## Por qué cinco no bastan

Tomar r=3, h=3, n=3+72t. Sus primeras entradas son impar, impar y par. El centro es 4+81t. Se tiene w=2 y J=3. Para llegar al paso 8 hay 32 subclases según t módulo 32. En 28 hay un paso de descenso certificado por el representante y la pendiente. En las otras cuatro, de índices 7, 11, 19 y 27, se descarta cualquier F en 8, incluso tras empezar más lejos en la progresión.

Un enlace anterior con la propiedad de espera permitiría fijar un miembro sin bajar hasta 8 y prolongar F hasta ese corte, contradicción. En el corte 9 funciona t=27. El origen 1947 se reúne con 1095 en 2774 en los pasos 9 y 5. La obstrucción se refiere a la regla de enlace y espera. No excluye reuniones con otros requisitos.

## Cómo se llegó a la cota

La primera construcción prolongaba la racha impar para compensar el coste de combinar dos pendientes distintas. Para X+1=2^(k+d)q se toma m=2ᵈq−1 cuando es menor. Tras k+d y d pasos, los sitios satisfacen B+1=3ᵏ(A+1). El [cierre de niveles](DirigirCifras.lean) requiere a lo sumo 8k+4 pasos. Reservar el doble de impares evita descender en ese tramo. Con k=h≥1 esto da 25h+12 y además un índice inicial menor que 2^(H−h). Con k=⌈3h/5⌉ basta h+24k+12 porque 3⁵<2⁸. El paso a J antes de tomar k=1 conserva la posición relativa del origen y da el plazo más corto de arriba, admitiendo empezar en una cola.

[PrefijoEnPie.lean](PrefijoEnPie.lean) y [AlturaEnPie.lean](AlturaEnPie.lean) formalizan las dos primeras cotas. [QuinceSesenta.lean](QuinceSesenta.lean) comprueba la lectura y la prolongación a una clase. [ParesEnPie.lean](ParesEnPie.lean) prueba `plazoPorPeso`. [SeisNecesarias.lean](SeisNecesarias.lean) verifica `cincoNoBastan` y `seisBastan` usando la [prueba de inexistencia de F](EjemplosArbol.lean). El [control físico](control_seis_necesarias.py) revisa las 32 subclases y el caso de igualdad. Lean 4.32.2 usa a lo sumo propext, Classical.choice y Quot.sound. Las dependencias externas a esta carpeta son las de [DirigirCifras](DOS_POR_CIFRA.md#comprobación).
