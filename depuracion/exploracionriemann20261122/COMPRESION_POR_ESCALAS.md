# Perdices. Cuántos destinos quedan en cualquier intervalo al mismo tiempo

En **cualquier** intervalo de 65 536 enteros no negativos, tras 16 pasos del atajo quedan a lo sumo **19 283** etiquetas distintas. Una etiqueta guarda el valor alcanzado **y** el número de salidas impares. El máximo se alcanza. Los puntos de una misma etiqueta también coinciden en el mapa clásico tras el mismo número de operaciones.

Hay además una cota para cualquier anchura m≥1. Escriba k=⌈log₂ m⌉. Las dos filas dan garantías simultáneas para las fuentes originales, uniformes en la posición del intervalo. Un plazo mayor conserva las igualdades ya alcanzadas.

| Plazo máximo en pasos del atajo | Número de etiquetas restantes |
|---|---:|
| 24k | ≤12 m^(97/100) |
| 40 000k | ≤12 m^(19/20) |

García y Tal ya probaron la escasez orbital en intervalos trasladados. El apéndice de David Leen obtiene cualquier exponente superior a H₂(log₃2)=0,949955527… para conjuntos orbitales. Weaver obtiene compresión etiquetada a tiempo k² y un exponente asintótico menor que H₂(log₃2) en su teorema A, con mejora de potencia inefectiva. Aquí se evalúan constantes pequeñas con una recurrencia de plazo lineal para dos exponentes concretos. La demostración que sigue es autónoma. La mejora asintótica externa queda fuera de la certificación local. [García–Tal, lema 3 y ecuación (6)](https://matwbn.icm.edu.pl/ksiazki/aa/aa90/aa9033.pdf) · [Leen, apéndice sobre sparsity](https://zenodo.org/records/23252397) · [Weaver, versión 3, teoremas A y 1](https://rstation.ai/problems/collatz/papers/28/v3).

## Un reloj que se abrevia cuando disminuye la anchura

Sea T(x)=x/2 para x par y (3x+1)/2 para x impar. Sea Sₖ(x) el número de salidas impares antes de k y Lₖ(x)=(Tᵏ(x),Sₖ(x)). Para B=24 o 40 000 defina t(k)=0 hasta k=3 y, desde k=4,

    g(k) = k−⌊k/B⌋−3,            t(k) = k+t(g(k)).

El reloj es no decreciente y t(k)≤Bk por inducción, pues B(k−g(k))≥k. F(k) es el máximo número de etiquetas a tiempo t(k) en cualquier intervalo de 2ᵏ fuentes. Sea R=2^α con α la potencia de la fila. Probaremos F(k)≤6Rᵏ.

Para el primer tramo de k pasos, cada palabra de paridad aparece una vez en el intervalo. Esto sigue de la biyección de paridades módulo 2ᵏ. Al peso s corresponden exactamente binom(k,s) fuentes. El intervalo ocupa a lo sumo dos bloques diádicos contiguos. Si sus índices son u y u+1, todas las imágenes de peso s caen en [3ˢu,3ˢ(u+2)). En efecto, una fuente x con 2ᵏu≤x<2ᵏ(u+2) tiene imagen ≥3ˢu por la cota afín inferior y <3ˢ(u+2) por el lema de techo de Vicuñas. [Lemas de transporte](../revision20261209/VicunasCorte.lean).

Llame bajo al peso con 3ˢ≤2^(k−⌊k/B⌋−4). Sus salidas caben en 2ʲ enteros, con j=⌈log₂(2·3ˢ)⌉≤g(k). Estos j son distintos para pesos distintos porque log₂3>1. Queda tiempo para aplicar F(j), y el peso ya acumulado es el mismo para toda esa rama. Una vez que dos etiquetas coinciden, cualquier prolongación común las conserva. Así, toda la contribución baja es a lo sumo la suma de F(j) para 0≤j≤k−3.

Para las fuentes altas sea p=log₃2. Use los parámetros (c,r)=(151/250,3/2) si B=24 y (6309/10000,12/7) si B=40 000. En ambas filas c<p(1−1/B) y p<16/25. Un peso alto satisface s>ck−4p. Al dar peso rˢ a cada palabra, la suma total es (1+r)ᵏ. Por tanto su número sin ponderar es a lo sumo

    r^(4p) [(1+r)/rᶜ]ᵏ ≤ 4Rᵏ.

Las desigualdades entre potencias son racionales tras eliminar los exponentes fraccionarios. Por ejemplo, la segunda fila usa 3²⁵²³⁶<2³⁹⁹⁹⁹ y 19¹⁰⁰⁰⁰<2⁹⁵⁰⁰·12⁶³⁰⁹·7³⁶⁹¹. Todas se comprobaron en el núcleo.

Para k≥4 resulta F(k)≤4Rᵏ+∑_{j≤k−3}F(j). Para k=3 la misma desigualdad es inmediata de F(3)≤8. Como R≥1,9 y R²(R−1)>3, se tiene 3∑_{j≤k−3}Rʲ≤Rᵏ. La inducción da 6Rᵏ, con base trivial. Para anchuras entre potencias de dos, 2ᵏ<2m salvo el caso trivial de igualdad con m, y el factor final es menor que 12. El certificado separado de las escalas discretas también permite usar el menor valor entre binom(k,s) y F(j) para cada peso bajo.

## Cuánto cambia al trasladar el intervalo

Para 0≤x<2ᵏ escriba Lₖ(x)=(y,s). El lema de techo da y<3ˢ y el traslado exacto da Lₖ(x+u2ᵏ)=(y+u3ˢ,s). Para cada s, bloques consecutivos de entrada desembocan en capas de salida disjuntas. Sea Aₖ el número de etiquetas en el bloque inicial y tome para cada etiqueta su primer y último representante l,f. En un intervalo de longitud b·2ᵏ con b≥1 y comienzo de resto r módulo 2ᵏ, el número exacto de etiquetas es

    b Aₖ + #{etiquetas con l<r≤f}.

Los b−1 bloques completos dan cada uno Aₖ. Entre las dos porciones de los extremos se ve cada etiqueta del bloque base una vez y una segunda vez exactamente cuando el corte la separa. Así se obtiene el máximo sobre **todas** las traslaciones sin recorrer comienzos grandes. Además, en todo ℕ el menor alumno de x con la misma etiqueta se halla en el mismo bloque diádico. Basta reemplazar el resto de x por el primero de su etiqueta.

| k | Aₖ | Máximo entre los intervalos de 2ᵏ enteros | Primer resto que lo alcanza |
|---:|---:|---:|---:|
| 6 | 38 | 40 | 19 |
| 12 | 1 535 | 1 540 | 1 103 |
| 16 | 19 275 | 19 283 | 9 331 |
| 18 | 68 835 | 68 845 | 141 113 |

A 18 pasos hay exactamente **68 835/262 144** de las clases sin compañero menor de etiqueta igual en todo ℕ. Este cociente difiere del máximo de la tercera columna porque el compañero puede quedar antes del comienzo del intervalo. [Cruce con los supervivientes de Vicuñas](../revision20261209/ALUMNOS_SINCRONOS.md).

## Consecuencia para las alturas de una fuga

En una órbita positiva inyectiva, dos fechas distintas siguen dando valores distintos después de cualquier número común de pasos. Cualquier intervalo de W enteros contiene, por tanto, **a lo sumo 12 W^(19/20)** valores de esa órbita, incluso si se visitan en fechas muy separadas. Desde un mínimo físico de valor w, la suma de los inversos de la cola es a lo sumo 12w^(−1/20)/(1−2^(−1/20)), al sumar sobre [2ʲw,2ʲ⁺¹w).

Para las [marcas excepcionales de última salida](UMBRALES_PUROS.md), el primer grupo que toca [X,2X] empieza en un mínimo w>16X/19. El coste logarítmico de todos los grupos posteriores es a lo sumo un tercio de la suma anterior. Cada marca de la franja cuesta al menos 1/(2X). Para X≥1 obtenemos

    #{H excepcional en [X,2X]} < 238 X^(19/20).

En efecto 8(19/16)^(1/20)/(1−2^(−1/20))<238, usando (19/16)^(1/20)<1,01 y 2^(−1/20)<0,966. Esto reemplaza en esa aplicación la potencia anterior 99/100. La posibilidad de una órbita inyectiva sigue abierta.

[Lean](CompresionPorEscalas.lean) prueba la banda orbital, el traslado de etiquetas, el máximo a k=4, las comparaciones numéricas, la suma geométrica, el cierre abstracto de la recurrencia y el paso de la cota lineal del reloj. La descomposición de las etiquetas, la cota binomial y su aplicación a alturas tienen prueba escrita. El [cotejo](cotejar_compresion_escalas.py) cuenta los cortes por dos métodos, calcula directamente todas las etiquetas base seleccionadas y contrasta también todos los traslados de un periodo a escala pequeña. [Evidencia](evidencia_compresion_escalas.txt).
