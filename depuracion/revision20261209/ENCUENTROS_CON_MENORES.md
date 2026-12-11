# Vicuñas. ¿Y si cualquier número menor puede alcanzar el camino del candidato?

Trabajamos con enteros positivos y el atajo T del laboratorio. Al candidato m le damos t pasos. Un alumno puede elegir **cualquier** a con 1≤a<m y dar tantos pasos como quiera, con un máximo de b pasos impares. Si alcanza cualquiera de los t+1 valores visitados por m, lo tacha. Bajo minimalidad, a llega a 1 y el encuentro excluye m. A esta regla se añaden el descenso real y los encuentros libres con las dos raíces triangulares del [inventario anterior](TACHADORES.md).

## Lo que se ve con 15

El candidato sigue el camino 15 → 23 → 35 → 53 → 80 → 40 → 20. Todavía está por encima de 15. Un alumno que eligió 13 llega a 20 en un paso. El descenso de 15 a 10 ocurre un paso después. En general, m=64k+15 y a=54k+13, con k≥0, llegan a 81k+20 en seis pasos de m y uno de a. Los seis valores son mayores que m. [Certificado en Lean](VicunasMenores.lean).

**Primer plazo exacto en los múltiplos de tres, con b=1.** Ningún m de esa población podía tener una predecesora impar que llegase directamente a m. Tampoco pertenece a 9X±1. A plazos 0 a 5 la regla ampliada añade cero descartes. Al paso 6, de las ocho clases de múltiplos de tres módulo 192 que aún no han descendido, elimina **exactamente una**, la clase de 15. Quedan 27, 39, 63, 111, 123, 135 y 159 módulo 192. La ganancia es 1/8 dentro de los supervivientes de esta población.

Para alcanzarlos desde a<m con un solo impar, la única posibilidad que puede llegar a y≥m es un solo paso impar. Con una división par adicional la imagen es a lo sumo (3a+2)/4<m. Se necesita y≡2 mod 3 y 2y−1<3m. Tras el último impar del camino de m, cada división por dos alterna los restos 2 y 1. Si el último paso fue impar, su predecesora impar es el valor anterior de m, que aún sigue por encima o al nivel de m. Así deben terminar al menos dos pasos pares. Con a lo sumo tres impares anteriores, se tiene y≤((3/2)³(m+1)−1)/4<m para m≥4. El 3 desciende en el paso cuatro. Hasta el paso seis sólo puede ganar la palabra 111100, que en binario corresponde a m≡15 mod 64. Sus múltiplos de tres dan la clase indicada. El número de clases de descenso se comprueba con los [dos censos](TACHADORES.md).

## Conteo exacto en clases para cualquier plazo fijo

En la tabla cada fila parte de los múltiplos de tres que sobreviven al descenso hasta t=32. Se admiten todos los puntos de encuentro y todos los enteros menores como testigos. La unidad es una clase módulo 3ᵇ·2³². Los números describen clases completas, desde su primer representante m≥2. El [cotejo riguroso de bordes](BORDES_ENCUENTROS.md) elimina todas las posibles excepciones individuales en estos plazos.

| Impares del testigo | Clases adicionales descartadas | Clases que siguen vivas | Fracción adicional descartada |
|---:|---:|---:|---:|
| 1 | 6 834 601 | 34 512 882 | 16,53 % |
| 2 | 21 213 609 | 102 828 840 | 17,10 % |
| 3 | 70 484 139 | 301 643 208 | 18,94 % |
| 4 | 282 523 356 | 833 858 685 | 25,31 % |
| 5 | 1 004 847 444 | 2 344 298 679 | 30,00 % |

Para cada resto de la imagen y módulo 3ᵇ, basta guardar la palabra inversa compatible de mayor pendiente directa Q=3ᵘ/2ᵛ. A igualdad de pendiente, los índices u,v son iguales y se prefiere el mayor aditivo B. La palabra vacía cubre Q=1. Una palabra con pendiente inferior a uno no alcanza y≥m desde una semilla menor, salvo posibles excepciones finitas a presupuesto fijo. En un prefijo con pendiente 3ˢ/2ʲ, un testigo menor existe para todos los m grandes de la clase exactamente cuando Q es mayor, o cuando hay empate y el aditivo de la palabra testigo supera el del prefijo. Sólo puede haber empate a tiempo positivo j≤⌊b log₂3⌋. Hasta entonces el programa lleva el aditivo del prefijo. Después le bastan el número de impares y el resto ternario actual, que se actualiza mediante T. Se descarta en cada paso la primera caída o el primer encuentro y se acumulan las multiplicidades.

Esta recurrencia permite contar a plazo arbitrario con b fijo. El [programa](censar_encuentros_menores.py) contrasta sus estados con la búsqueda física de todos los antepasados en períodos completos a plazos pequeños. Con b=1, el ejemplo de seis pasos seguido de cualquiera de las Dₜ₋₆ continuaciones garantiza una ganancia de al menos 1/64 entre los supervivientes al descenso para **todo** t≥6. En sentido contrario, con b fijo y t≥b la construcción de abajo protege al menos una fracción 1/[3^(b−1)·2ᵇ] de los múltiplos de tres que superan el descenso, en densidad natural. Al prescribir b impares iniciales y cualquier continuación de Dₜ₋ᵦ, la desigualdad Dₜ≤2ᵇDₜ₋ᵦ da esa fracción sin usar una independencia estadística.

## Un obstáculo que vale para todos los candidatos

Escriba v₃(m) para el número de factores tres de m. Si m empieza con j pasos impares consecutivos y un entero menor a alcanza Tʲ(m), **el camino desde a tiene por lo menos j+v₃(m)+1 pasos impares**. Se incluye j=0. En particular, si 3ᵇ divide a m, ningún testigo con presupuesto b llega a un punto de esa subida inicial. El caso m=5, j=1 muestra que la cota puede alcanzarse: 5 → 8 y 3 → 5 → 8.

**Prueba.** Una palabra de longitud h con s impares lleva x a (3ˢx+B)/2ʰ, con 0≤B≤3ʰ−2ʰ. En los reales positivos cada paso par reduce x+1 y cada impar lo multiplica por 3/2. Si a<m llega al final de los j impares de m con s impares propios, necesariamente s>j. Escriba la longitud del testigo como r+j y corte su palabra después de r pasos. Sean p y q los contadores impares de las dos partes, z el valor intermedio y y el final. Se tiene p+q=s y p>0.

Suponga que 3^(s−j) divide a m y escriba m=3^(s−j)u. En los últimos j pasos, el término aditivo máximo se alcanza con todos los pasos impares. Así

    3ʲm + (3ʲ−2ʲ) = 2ʲ y ≤ 3ᑫ z + (3ʲ−2ʲ), de donde z ≥ 3ᵖu.

Si a<2ʳu, después de r pasos reales se tendría z<3ᵖu. En efecto, al partir por debajo de un techo par 2w, el paso par lleva por debajo de w y el paso impar por debajo de 3w. Iterar consume los r factores de dos del techo. Si a=2ʳu, esos r pasos son todos pares, imposible porque p>0. Luego a≥2ʳu+1. Por otra parte,

    3ˢ a ≤ 2^(r+j) y = 2ʳ[3ʲm + 3ʲ−2ʲ].

Sustituyendo a≥2ʳu+1 y m=3^(s−j)u se cancela el término común. Queda 3ˢ≤2ʳ(3ʲ−2ʲ)<2ʳ3ʲ. De ahí 3^(s−j)<2ʳ y m<2ʳu<a, contradicción. El [teorema presupuesto_necesario de Lean](VicunasMenores.lean) demuestra la desigualdad para todos los enteros y plazos indicados. El [contraste por enteros](cotejar_encuentros_menores.py) recorre todos los testigos menores de cada candidato examinado y admite cualquier duración compatible con el presupuesto.

## Cuántos sobreviven a todos esos encuentros

Sea H=0,9499555… la entropía definida en [Ventanas](VENTANAS_TACHADORES.md). Fijados c>1 y C, para t≤log₂Y+C y **b fijo**, la población que supera la criba ampliada en [Y,cY) sigue siendo del orden de Y·2^{−(1−H)t}/(1+t)^{3/2}. Las constantes pueden depender de b. Para t=⌊log₂Y⌋ y b=o(log Y), la cantidad es **Y^{H+o(1)}**. En ambas cuentas se pueden admitir además, sin tope, las predecesoras directas menores de m, pues el conjunto protegido que construimos sólo contiene múltiplos de tres.

Para la cota inferior tome b≥1, que también basta para cubrir b=0. Elija m≡0 mod 3ᵇ y comience con b pasos impares. La subida inicial está protegida por el lema. Desde su cima x, todo valor posterior que se mantenga al menos en x sigue protegido, porque x+1=(3/2)ᵇ(m+1) y un testigo menor con s≤b impares sólo llega a valores z con z+1≤(3/2)ᵇm. Además estos m quedan fuera de ambas familias triangulares. Sea L el menor entero no negativo que cumple 2·3ᵇ·2^(t−L)≤(c−1)Y. Para ventanas suficientemente grandes en los regímenes indicados, L≤b log₂3+O(1). Tome K=⌈L log(2)/log(3/2)⌉. Después de los b impares, elija cualquier palabra de Dₙ con n=t−b−K−L, añada K impares y deje libres los últimos L pasos. El producto en el tramo de Dₙ nunca cae por debajo de uno. Los K impares permiten afrontar hasta L divisiones por dos sin bajar de x.

Cada elección da una clase distinta módulo 3ᵇ·2^(t−L), por el teorema chino de los restos. En la ventana hay al menos (c−1)Y/[2·3ᵇ·2^(t−L)] representantes de cada clase. Para b fijo se usa Dₜ≤2^(b+K+L)Dₙ. Los t pequeños que den n<0 para Y grande tienen L=K=0 y t<b; allí sirve la palabra de t impares. La cota superior viene de contar tan sólo quienes pasan el descenso. Para t=⌊log₂Y⌋ y b=o(log Y), n=t−o(log Y), y el resultado sigue de Dₙ=2^{Hn+O(log(n+1))}.

**Presupuesto proporcional al número de dígitos.** A t=⌊log₂Y⌋, si b=⌊βt⌋ con 0<β<1/A y A=1+log₂3+ln3/ln(3/2), el mismo recuento conserva al menos Y^{H(1−Aβ)+o(1)} candidatos. En efecto, L=b log₂3+O(1), K=b ln3/ln(3/2)+O(1) y n=(1−Aβ)t+O(1). En particular 1/A≈0,188876. Es una garantía para ese intervalo de presupuestos, sin afirmación de optimalidad.

Como corolario condicional a Petojević–Tamura y Leen, para t+b=o(log Y) y con el tope b también en los antepasados directos, la ley del mínimo sigue siendo la global de Leen. Una palabra testigo con s≤b impares que llega a y≥m desde a<m tiene longitud ℓ≤1+b log₂3 para Y grande: su aditivo dividido por 2^ℓ está acotado por (3/2)ᵇ−1, al tomar todos los impares y omitir los pares desde cero. Para m≥Y, esto obliga a 3ˢ/2^ℓ>1/2. A t,b fijos la compatibilidad del testigo se decide módulo 3ˢ y la trayectoria de m módulo 2ᵗ. La comparación estricta a<m tras sustituir 2ʲy=3ʰm+B es una desigualdad entera lineal en m. Si el coeficiente no se anula, el punto de cambio está acotado por 2^ℓ3ᵗ+2ᵗ3^ℓ; si se anula, decide el término constante para toda la clase. La positividad está garantizada por y>0 y la palabra compatible. Así, por encima de Y^{o(1)}, todos los filtros seleccionan clases completas de módulo 2ᵗ3^max(2,b). La clase de múltiplos de 3^max(1,b) que empieza con t impares asegura que hay supervivientes. Se aplica la [transferencia de Petojević–Tamura y Leen](DESTINOS_TRAS_LA_CRIBA.md).

[Ejemplo formal](VicunasMenores.lean) · [Verificación física](cotejar_encuentros_menores.py) · [Resultados reproducibles](evidencia_encuentros_menores.txt). La estimación de población y la transferencia de la ley del mínimo tienen prueba escrita.

Con reloj ilimitado, las [rampas de múltiplos de tres](RAMPAS_SIN_TOPE.md) conservan al menos el 97,0279 % en su progresión. Para el primer sitio se conocen el [coste mínimo exacto](COSTO_PRIMER_PASO.md) y una [cota por valoración](VISITAS_POR_VALORACION.md).
