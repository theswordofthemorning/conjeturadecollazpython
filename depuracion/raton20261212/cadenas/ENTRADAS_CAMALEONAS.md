# Camaleonas · La altura que entra y sale de cada repetición

[Ratón](../RATON.md) · [Camaleonas](../CAMALEONAS.md) · [Peso reutilizado](REPETICIONES_CAMALEONAS.md)

**Si se reutiliza al menos la mitad del peso total W con a lo sumo 2W piezas y los valores son distintos, el peso F de los impares satisface**

    F ≥ 697 W/1000 − 4.                                            (1)

[Lean verifica (1)](MitadEntrada.lean) para todo horizonte finito. Al crecer W hacia infinito en esas condiciones la [desigualdad general](FrecuenciaEntrada.lean) da incluso liminf F/W≥0,697455… . Para una órbita inyectiva fija hay además una deducción escrita que exige al menos un 81,01 % de impares en prefijos arbitrariamente largos. Las dos frecuencias se calculan de forma distinta.

La cota (1) se vuelve positiva con W>4000/697≈5,74 y supera log₃ 2 al dividir por W sólo con W>60,54… . En particular no sirve para el 27. La primera desigualdad de la prueba sí mejora una cota finita para ese caso. Toda la ficha es elemental. No se usa PrecioFijo, Rhin, abc ni una regularidad estadística de las paridades.

## Lectura y unidades

Usamos x₀=x>0 entero, x_{t+1}=T(x_t), con T(y)=y/2 si y es par y (3y+1)/2 si es impar. Se sigue tras 1. Escribimos o_t=x_t mod 2. Se leen n símbolos en [0,n). La salida x_n se incluye sólo cuando se calcula la altura final. Ponemos

    α = log₂ 3,      β = α−1,       λ = 1/α,       z_t = log₂(x_t+1).

Una [partición abierta](REPETICIONES_CAMALEONAS.md#qué-se-cuenta) tiene m piezas disjuntas (a,l,h) que cubren [0,n). En cada una, 1≤h≤l, r=l−h y o_{a+j}=o_{a+h+j} para 0≤j<r. Si r>0 se exige x_a≠x_{a+h}. El período h puede cambiar, admitir una última copia incompleta o valer l. Los pesos w_t≥0 son no crecientes, con un peso adicional w_n para la salida. Definimos

    Rᵢ = ∑_{0≤j<r} w_{a+h+j},    R = ∑ Rᵢ,    S = ∑ Rᵢ²,
    W = ∑_{t<n} w_t,              F = ∑_{t<n} o_t w_t,
    A = ∑_{t<n} z_t w_t²,         V = ∑_{t<n} w_t².

Desde la sección de frecuencia tomamos w_t=1/(B+t) para un entero B≥1 con x<2^B. En (1) se exige que x₀,…,x_{n−1} sean distintos. Esto incluye las vueltas de período mínimo y los prefijos anteriores al primer retorno. El balance siguiente sólo necesita que la partición sea abierta.

## Cómo se evita cobrar dos veces el pasado

La altura satisface −1≤z_{t+1}−z_t≤β y la igualdad superior se alcanza en cada impar. Sea

    D = (1/2) ∑_{t<n} z_{t+1}² (w_t²−w_{t+1}²).

Entonces

    (α+1) S + z_n² w_n² + D ≤ α(2 A + β V) + z₀² w₀².              (2)

Por Cauchy R²≤mS. La altura inicial aparece sólo una vez, sin multiplicarse por m en (2). La constante principal de A en la cota de S es 2α/(α+1)=1,226294… . La [cota anterior](REPETICIONES_CAMALEONAS.md#el-coste-elemental-y-su-constante) con factor óptimo 2 usa ⌊log₂ x_t⌋ y carece de términos de frontera. Conviene calcular ambas.

**Prueba.** Para cada paso t abreviemos z=z_t, y=z_{t+1}, v=w_t, w=w_{t+1}. Repartimos el lado derecho de (2) tras descontar la salida y D usando

    G_t = α(2z+β)v² + z²v² − y²w² − y²(v²−w²)/2.

Se tiene G_t≥0. En efecto y≤z+β, v≥w y α(2z+β)+z²−(z+β)²=2z+β. Para k≥1 con z≥k, escribamos s=k−1 y L(k,z,v)=2k(z−k)v². Se cumple

    (α+1)(2k−1)v² + L(k,z,v) ≤ G_t + L(k−1,y,w).                  (3)

La diferencia entre la derecha y la izquierda es exactamente

    [(z+β−s)²−(y−s)²] v² + (y−2s)²(v²−w²)/2.

Ambos sumandos son no negativos pues s≤z−1≤y≤z+β.

En cada pieza con r>0, 2^r divide la diferencia no nula entre x_a y x_{a+h}. El índice u del mayor de los dos satisface z_u≥r. Desde u aplicamos (3) r veces, con k=r,r−1,…,1. La altura baja a lo sumo una unidad por paso. Se cancela L en el interior, su valor final es cero y el inicial es no negativo. Por tanto

    ∑_{u≤t<u+r} G_t ≥ (α+1)∑_{j<r} (2(r−j)−1) w_{u+j}²
                     ≥ (α+1)(∑_{j<r} w_{u+j})² ≥ (α+1)Rᵢ².

Para la segunda desigualdad, en el desarrollo del cuadrado cada producto con un sitio posterior vale a lo sumo el cuadrado del peso anterior. Cada intervalo [u,u+r) cabe en su pieza. Sumamos sin solapamientos y usamos G_t≥0 para los sitios sobrantes. Al sumar todos los G_t se cancelan las alturas intermedias y queda (2).

## Frecuencia de impares sin una premisa de crecimiento

Aquí se usan los pesos armónicos y los n valores distintos. Para todo c real sea

    D_c = ∑_{t<n} (z_t w_t−c)² w_t.

Las dos estimaciones auxiliares son

    A ≤ α F − W + 5,           D_c + 2c A ≤ D + c² W + 1.           (4)

Para la primera, Δz_t=z_{t+1}−z_t satisface

    0 ≤ Δz_t+1−α o_t ≤ 2/(x_t+1).

En un impar el residuo es cero. En un par es log₂(1+1/(x_t+1)), y ln 2≥1/2. Por w_{t+1}²≤w_t−w_{t+1}, al sumar se obtiene A≤∑ w_t Δz_t + z₀(w₀+w₀²). La frontera es a lo sumo 2. El residuo ponderado suma a lo sumo V+∑1/(x_t+1)²≤2+1 porque los valores son distintos. Para la segunda estimación usamos w_{t+1}³≤(w_t²−w_{t+1}²)/2 y z₀² w₀³≤1.

Sustituyendo en (2), para **todo c≤α** resulta

    (α+1) S + D_c + z_n² w_n²
       ≤ 2(α−c)(α F−W+5) + c² W + 2αβ + 2.                        (5)

Si m≤2W y R≥W/2, entonces S≥W/8 cuando W>0. Con c=1/10, 79/50≤α≤65/41 y descartando D_c y la salida se obtiene (1). Las dos comparaciones racionales se verifican elevando a potencias enteras. El caso vacío cumple (1) directamente.

## Dos consecuencias en escalas largas

**Frecuencia ponderada.** Si W→∞, m≤M W y R≥ρ W con constantes M>0 y ρ>0, pongamos p=liminf F/W a lo largo de esas lecturas. En (5) dividimos por W y usamos S/W≥ρ²/M. Para cada c≤α,

    (α+1)ρ²/M ≤ 2(α−c)(αp−1)+c².

Como p≤1, se puede elegir c=αp−1. Se obtiene

    p ≥ 1+λ−√(1−(α+1)ρ²/(α² M)).                                (6)

Un radicando negativo o un lado derecho mayor que uno excluyen esa familia. Para M=2, ρ=1/2 la expresión vale 0,697455203… . La cota se refiere a la fracción armónica en las lecturas que cumplen las condiciones.

**Frecuencia ordinaria en prefijos.** En una órbita inyectiva fija y con B fijo, si las condiciones se cumplen para infinitas longitudes, entonces

    limsup_{t→∞} P(t)/t ≥ λ exp(ρ/M),         P(t)=∑_{j<t} o_j.     (7)

Aquí basta una comparación puntual. Para la elección de u de la prueba de (2), escribimos b=B+u. Por monotonía, por comparación con la integral en cada sitio y por r≤z_u,

    Rᵢ ≤ W(b,r) ≤ ln(1+r/b)+1/b−1/(b+r)
                ≤ ln(1+z_u/b)+1/b−1/(b+r).

En esta fórmula W(b,r)=∑_{j<r}1/(b+j). Los términos de borde suman a lo sumo 1/B, pues los intervalos [u,u+r) son disjuntos. Las piezas con r=0 no aportan nada. Para cualquier U fijo, hay a lo sumo U índices u<U y su contribución está acotada independientemente de n. Por tanto, para g=limsup z_t/(B+t), se obtiene ρ≤M ln(1+g). Del primer paso de (4), la suma sin pesos de los residuos hasta t es a lo sumo 2∑_{i=1}^t 1/(i+1)≤2 ln(1+t). Luego g=α limsup P(t)/t−1. Esto da (7).

En particular ρ/M≤ln α. Para M=2 y ρ=1/2, (7) exige un límite superior al menos 0,810129839… . Los prefijos con proporción de impares alta pueden acabar antes de la longitud n que originó la partición. (7) y (6) tienen distintos cuantificadores. Son deducciones escritas.

## Una vuelta y el orden de los impares

Con pesos constantes iguales a uno, rᵢ=lᵢ−hᵢ y J=∑_{t<n}(t+1)o_t. Se tiene

    (α+1)∑rᵢ² + 2α²J + z_n² ≤ α n(2z_n+n+α)+z₀².                 (8)

En efecto, Δz_t+1≥α o_t. Multiplicamos por t+1 y sumamos para obtener 2∑z_t+2αJ≤n(2z_n+n+1). Basta sustituir en (2). Para una vuelta mínima z_n=z₀ y todas las particiones son abiertas. Si q es el número de impares, J=q(q+1)/2 más el número de pares de índices i<j con o_i=0, o_j=1.

**Límite de este control.** Supongamos que se ensayan paridades candidatas y alturas extremas z₀,z_n. La mayor altura posible en cada t bajo las dos cotas de pendiente es

    Y_t = mín(z₀+βt, z_n+n−t−α∑_{t≤j<n}o_j).

Si esta secuencia es no negativa, coincide con los extremos dados y pasa cada control local r≤máx(Y_a,Y_{a+h}), entonces satisface (8) para esa partición. En efecto, ambas sucesiones cuyo mínimo se toma tienen incrementos entre α o_t−1 y β. Su mínimo conserva ambas cotas. Se puede repetir la prueba de (2) con Y, eligiendo u en cada pieza por el control local, y volver a sumar los incrementos para (8). Por tanto el resumen global (8) no elimina candidatos que ya pasan todos esos controles. Las cotas de pendiente no bastan para decidir si una palabra proviene de la órbita propuesta.

## Evidencia

- [AlturaAnterior](AlturaAnterior.lean), [PrecioEntrada](PrecioEntrada.lean) y [FronterasEntrada](FronterasEntrada.lean) verifican (3), el reparto por piezas y (2) con cualquier peso no negativo no creciente.
- [RelojImpar](RelojImpar.lean) y [EntradaCiclos](EntradaCiclos.lean) prueban (8) y las especializaciones al período mínimo. La observación sobre Y_t es escrita.
- [PesosEntrada](PesosEntrada.lean), [ErrorEntrada](ErrorEntrada.lean), [MediaEntrada](MediaEntrada.lean), [FrecuenciaEntrada](FrecuenciaEntrada.lean) y [MitadEntrada](MitadEntrada.lean) verifican (4), (5) y (1). Las conclusiones asintóticas (6) y (7) no se incluyen en la formalización.

Desde esta carpeta, con Mathlib local, se reproduce con

    python3 -I control_entradas.py --longitud 12 --escala 1024 --origen 27 --pasos 70
    sh comprobar_entradas.sh

El [control independiente](control_entradas.py) admite las piezas por divisibilidad y comprueba sus paridades. Para encerrar log₂ y entre racionales con denominador 1024 se usan los bits de y^1024. Las sumas de pesos usan denominador común y las comparaciones se hacen con enteros o fracciones. Por programación dinámica se maximiza la suma de cuadrados, se cuenta cuántas particiones admite cada prefijo y se maximiza R por número de piezas. Así se comprueban los extremos sin enumerar cada partición.

En [4096 orígenes y doce entradas](evidencia_entradas.txt) se contaron 39240352 particiones abiertas. La cota de S obtenida de (2) mejoró la anterior en al menos 3645 inicios. En los 4052 con valores distintos se controló (5) para c=0, 1/10 y 1/2. Hubo 23 parejas de origen y número de piezas que satisfacían las premisas de (1). El coste fue 4,82 s con 14676 KiB.

Para x=27, B=5 y n=70, W=2,804688… y J=1222. El máximo de ∑rᵢ² es 171. Los siguientes valores corresponden a la suma S de los cuadrados de los pesos individuales, con seis decimales por defecto.

| Magnitud | Valor |
|---|---:|
| Techo anterior | 2,349728 |
| Techo de (2) con intervalos exteriores | 1,749745 |
| Máximo calculado por programación dinámica | 0,304541 |

El [53,83 % de la ficha anterior](REPETICIONES_CAMALEONAS.md#qué-se-cuenta) corresponde a maximizar R/W. Las particiones que optimizan R y S pueden diferir.

La [compilación desde una carpeta vacía](comprobar_entradas.sh) con Lean 4.32.2 y Mathlib local tardó 325,79 s y alcanzó 5115912 KiB de máximo residente por proceso. Se cotejaron las [40 consultas de axiomas](axiomas_entradas.txt) y los enunciados de control de los diez módulos nuevos sin `sorryAx`. Una segunda revisión de los diez con `LEAN_NUM_THREADS=1 leanchecker --verbose` tomó 45,70 s y 2338828 KiB. Emplea el mismo núcleo de Lean.

Las [clases del cociente de una pieza](../abc/UNIONES_CAMALEONAS.md#qué-fijan-el-pasado-y-el-futuro-de-una-pieza) ya determinan cuánto se puede conservar del saldo en función del pasado y el futuro.

## Siguiente problema

En (3) se descartó L(r,z_u,w_u). Si x_{a+h}−x_a=2^r k, con k entero no nulo, se tiene z_u≥r+log₂|k|. Así puede conservarse en la izquierda de (2) una suma de 2r w_u² log₂|k|. Para que sea útil antes de conocer x, estudiar las clases de k impuestas por la palabra de un período y por las paridades anteriores. Sigue abierto si una órbita inyectiva tendría que admitir particiones con la reutilización exigida en (1).
