# Camaleonas · Al menos 82 desacuerdos con cada rotación

[Camaleonas](../CAMALEONAS.md) · [Orden y distribución](ORDEN_CAMALEONAS.md) · [Enlace entre mitades](../EMPALME_CAMALEONAS.md) · [Enunciado Lean](GirosPropios.lean) · [Verificación](comprobar_giros.sh) · [Axiomas](axiomas_giros.txt)

La [extensión por pesos de las ventanas](PESO_CAMALEONAS.md) eleva a 94 la cota general de 82 obtenida aquí con las dos premisas externas. El [peso de llegada](CIERRE_CAMALEONAS.md) permite llegar a 100 y el [control de los descensos](AJUSTE_CAMALEONAS.md) a 102.

**En un ciclo positivo entero que no pasa por 1, cada giro propio de la palabra de paridades difiere del original en al menos 82 posiciones.** No hay restricción sobre el máximo común divisor del giro y el período. Para un período par, la comparación de las dos mitades da al menos 41 posiciones distintas, porque la rotación de media vuelta cuenta dos veces cada diferencia. El [argumento específico de la media vuelta](MEDIA_CAMALEONAS.md) eleva esa cota a 82 entre mitades y 164 en la vuelta completa. El [giro de un tercio o dos tercios](TERCIOS_CAMALEONAS.md) exige 238 en la vuelta completa.

El resultado impone una condición necesaria. Sigue abierto si existe tal ciclo. La prueba no excluye trayectorias divergentes.

## Mapa, índices y premisas

Se usa el atajo T(x)=x/2 para x par y (3x+1)/2 para x impar. La unidad de tiempo es un paso de T. Sea xᵢ=T^i(x₀) con x₀ entero positivo, de período mínimo n. Escribimos wᵢ=xᵢ mod 2, con índices módulo n. Para 0<h<n definimos

    s(h) = #{0≤i<n : wᵢ≠wᵢ₊ₕ}.

La afirmación vale para cada h y cada fase de partida. El símbolo s aquí cuenta desacuerdos, a diferencia del peso de una sola palabra en la [nota de perfiles](../PERFILES_CAMALEONAS.md). Todos los argumentos son deterministas.

[giros_propios](GirosPropios.lean) comprueba la deducción con las siguientes premisas explícitas.

- **Verificacion71.** Todo positivo menor que 2^71 llega a 1. El [proyecto de David Bařina](https://pcbarina.fit.vutbr.cz/) registra ese hito el 15 de enero de 2025. El mapa clásico y el atajo tienen la misma llegada a 1. Aquí no se repitió ese cálculo. Si se da directamente el mínimo m≥2^71, se usa [ochenta_dos](OchentaDos.lean) desde m.
- **CotaRhin.** Para u,v enteros con H=max(|u|,|v|)≥2, se usa |u log 2+v log 3|≥H^(−13,3). Es la especialización homogénea de [Rhin, p. 160, (7)](https://doi.org/10.1007/978-1-4757-4267-1_11) que emplea [Ocelotas](../../cst20260930/OcelotasRhin.lean). Véase el [cotejo de la proposición original](../../cst20260930/revision_rozier_20261016/REVISION.md). Sólo hace falta para periodos n≥2^65. Para cualquier n basta en su lugar m≤n^15.

La primera premisa impone m≥2^71 porque si una fase alcanzara 1 lo harían todas. La segunda sólo se usa para pasar de períodos acotados a arbitrarios. Lean no prueba estas dos entradas externas.

## Dos fases y una razón acotada

Fijamos h y escribimos yᵢ=xᵢ₊ₕ, s=s(h). Los pares de paridades 01 y 10 aparecen s/2 veces cada uno porque se comparan dos palabras del mismo peso. Las fases son distintas en todo sitio por minimalidad del período.

Si y+1≤R(x+1) con R≥1, después de un paso la misma cota vale con R, salvo en el par 01 donde basta 3R. Para un impar, T(x)+1=3(x+1)/2. Para un par, T(x)+1=(x+2)/2. Sustituir en los cuatro casos da la regla. Como las dos listas de entradas son rotaciones, alguna posición satisface yᵢ≤xᵢ. Desde ella, en una vuelta se multiplica la cota a lo sumo s/2 veces. Por tanto, en **todas** las fases,

    yᵢ+1 ≤ 3^(s/2)(xᵢ+1).                                         (1)

[RotacionesCamaleonas](RotacionesCamaleonas.lean) demuestra la regla, el balance de los dos tipos de desacuerdo y la invariancia al cambiar de fase. El argumento no usa el orden de h en el grupo cíclico.

## Cuánto puede durar una comparación sin reunión

Para dos entradas x,y con las mismas B paridades iniciales y p impares en ellas se cumple

    2^B (T^B(x)−T^B(y)) = 3^p (x−y).

De ahí que 2^B divida la diferencia inicial y 3^p divida la final. Si ambas entradas son menores que 2^B, coinciden. Si ambas salidas son menores que 3^p, coinciden las salidas. Son [igualdad_inicial e igualdad_final](RotacionesCamaleonas.lean), en correspondencia con las dos lecturas del Ratón.

Partiendo de dos positivos menores que 2^B, si al cabo de N pasos las salidas aún son distintas y ha habido a lo sumo t desacuerdos, se obtiene

    N < F(B,t) = B₀+B₁+…+Bₜ,    B₀=B,    Bᵢ₊₁=⌈65 Bᵢ/41⌉.          (2)

Si hay al menos B pasos, en los primeros B debe ocurrir algún desacuerdo. Cada salida es menor que 3^B porque T(z)+1≤3(z+1)/2. La desigualdad 3^41≤2^65 permite empezar el tramo siguiente con el ancho B₁. Repetir hasta agotar los desacuerdos da (2). [PlazoDesacuerdos](PlazoDesacuerdos.lean) incluye también la monotonía y F(2B,t)≤2F(B,t). Para dos fases distintas de un ciclo no hay reunión simultánea, ni siquiera al terminar una vuelta.

## Primera reducción del período

En lo que sigue se supone por contradicción s≤80. Como 3^40≤2^64, si m<2^b entonces n<F(b+64,80) aplicando (1) y (2) desde el mínimo.

Sea q el número de impares de una vuelta y sea Δ=n log 2−q log 3, con logaritmos naturales. Al multiplicar los cocientes de pasos y tomar logaritmos,

    0 < Δ = Σ_{i con wᵢ=1} log(1+1/(3xᵢ)) ≤ n/(3m).   (3)

El mínimo es impar, porque siendo par su siguiente valor sería menor. Con Rhin, Δ≥n^(−13,3)≥n^(−14), de modo que m≤n^15. Si l=⌊log₂ n⌋≥65, cabe tomar b=15(l+1). Pero

    F(1054,80) = 29253879688476529930 < 2^65.

Al aumentar l en uno, el argumento 15(l+1)+64 crece a lo sumo al doble, y F crece a lo sumo al doble. Por inducción n<F(15(l+1)+64,80)<2^l, imposible. Luego n<2^65. [TramosBajos](TramosBajos.lean) comprueba esta parte entera y [ProductoVuelta](ProductoVuelta.lean) demuestra (3).

## Tres pares de aproximaciones

| n menor que | a | b | c | d | Δ al menos |
|---:|---:|---:|---:|---:|---:|
| 2^65 | 7354673373747273033 | 4640282259296926456 | 36143248623210700400 | 22803850947114245497 | 25/10^21 |
| 7354673373747273033 | 630118245525664765 | 397560349370386783 | 6724555128221608268 | 4242721909926539673 | 15/10^20 |
| 630118245525664765 | 206745572560704147 | 130441933147714940 | 423372672964960618 | 267118416222671843 | 17/10^19 |

Para cada fila se verifica ad−bc=1, a log 2−b log 3 positivo y c log 2−d log 3 negativo. En la descomposición (n,q)=i(a,b)+j(c,d) los coeficientes son enteros. Como Δ>0 y q≥0, i=dn−cq≥1. Como n<a+c, j≤0. Por tanto Δ≥a log 2−b log 3.

[BandasLog](BandasLog.lean) encierra log(3/2) y log(4/3) mediante la serie de log((1+z)/(1−z)), con z=1/5 y 1/7, 32 y 26 términos respectivamente y resto explícito. [SepararVueltas](SepararVueltas.lean) aplica los intervalos y las identidades anteriores. No se presupone que los pares provengan de fracciones continuas.

La primera fila y (3) dan m<2^129. Volvemos a aplicar (2) y obtenemos

    n < F(193,80) = 5372929500705753966 < 7354673373747273033.

Quedan los dos últimos rangos de la tabla.

## Cómo se agrupan los valores bajos

Comenzamos en x₀=m. Llamamos bajo a un índice i<n con xᵢ<2^130. Por (1), ambas fases son entonces menores que 2^195. Sea dᵢ el número de desacuerdos en [0,i), sin contar la entrada i. Si i es bajo y i≤j≤n, se cumple por (2)

    j−i < F(195,dⱼ−dᵢ).                                            (4)

Por ello todos los índices bajos con el mismo dᵢ caben en **195 posiciones consecutivas**, empezando en el primero de ellos. Hay a lo sumo 81 valores de dᵢ.

Si n≥630118245525664765, sólo hacen falta **seis grupos**. La prueba usa

    F(195,4)  = 3014,
    F(195,40) = 53724083854,
    F(195,75) = 542877095324105436.

1. Si 5≤dᵢ≤75 en un índice bajo, al partir en i cada parte tiene a lo sumo 75 desacuerdos y alguna a lo sumo 40. Por (4) desde 0 y desde i, n<F(195,75)+F(195,40), imposible.
2. Sean i,j bajos con dᵢ≤4 y dⱼ≥76. Necesariamente i<j. Si dⱼ−dᵢ≤75, al partir en ambos índices se tendría n<2F(195,4)+F(195,75), también imposible.
3. A cada dᵢ≤4 se le deja su valor. De cada dⱼ≥76 se resta 75. Las etiquetas así obtenidas van de 0 a 5. Por el punto 2 las del segundo grupo superan a todas las del primero. Por tanto una misma etiqueta sigue correspondiendo a un mismo número de desacuerdos.

Los dos cortes están en [TramosBajos](TramosBajos.lean) y la compresión de etiquetas en [CargosBajos](CargosBajos.lean). Si los dos tramos comparados no fueran fases de una misma órbita periódica, haría falta justificar por separado el control de tamaños y la ausencia de reunión.

## La suma que impide cerrar la vuelta

Escribimos M=2^71. Para cada entrada impar baja x asignamos el menor de los enteros 4,6,9 que satisface 9M≤entero·x. Existe porque x≥M. Los pares y los valores altos reciben cero. En tres entradas consecutivas la suma de estos cargos es a lo sumo 19. Si alguna tiene cargo cero basta 9+9. Si las tres tienen cargo positivo, son impares y la segunda es al menos 3M/2 y la tercera al menos 9M/4. Basta entonces 9+6+4.

Por tanto cada etiqueta aporta a lo sumo 65·19, agrupando sus 195 posiciones en triples. Aquí se acota por exceso dentro de cada tramo. Si los tramos se solapan se puede cobrar de más, sin que se pierda la cota superior. [SumaCargos](SumaCargos.lean) verifica la cuenta incluyendo índices ausentes y extremos.

Al multiplicar (3) por 27M, cada impar bajo aporta a lo sumo su cargo y cada impar alto aporta a lo sumo 9M/2^130=9/2^59. Si J es el número de etiquetas disponibles, resulta

    27M Δ ≤ 65·19·J + 9n/2^59.                                     (5)

La tabla de aproximaciones acota el mismo lado izquierdo por debajo. Los enteros de la tabla siguiente se redondean hacia fuera para exhibir la contradicción.

| Período n, ya menor que 7354673373747273033 | J | Cota superior por (5) | Cota inferior por Δ |
|---|---:|---:|---:|
| n≥630118245525664765 | 6 | <7525 | >9562 |
| n<630118245525664765 | 81 | <100150 | >108378 |

Así s>80. Por paridad, s≥82. [OchentaDos](OchentaDos.lean) combina ambas desigualdades y [GirosPropios](GirosPropios.lean) traslada la conclusión a cualquier fase y al recuento de Hamming literal.

## Otros períodos y media vuelta

[PlazoGiros](PlazoGiros.lean) da una familia de cotas sin usar Bařina. Con Rhin, para L≥1 y n≥2^L, si 3^⌊t/2⌋≤2^r y F(15(L+1)+r,t)<2^L, entonces s>t. El argumento vuelve a usar m≤n^15 y la inducción por duplicación. En particular, con L=100, t=132 y r=105 se obtiene

    n≥2^100  ⇒  s≥134.

Para n=2l y h=l, a la mitad del recorrido las dos fases intercambian papeles. Hay exactamente s/2 desacuerdos en [0,l). Con m<2^b y 3^(s/2)≤2^r, resulta l<F(b+r,s/2). Este plazo específico se comprobó por separado.

**Consecuencia asintótica escrita.** Con α=log₂ 3 se puede usar Bᵢ₊₁=⌈α Bᵢ⌉ en (2). La prueba sólo necesita 3^Bᵢ≤2^Bᵢ₊₁. Desde el mínimo, B₀=⌈log₂(m+1)+αs/2⌉ sirve por (1). Como Bᵢ≤α^i(B₀+1/(α−1)), se obtiene n≤C·α^s(log n+s+1) con C absoluto usando Rhin. Para s≤2 log_α n se toma logaritmo, y para s mayor la conclusión ya vale. En toda sucesión hipotética de ciclos de períodos crecientes,

    s(h) ≥ log_α n − O(log log n),

uniformemente en todos los giros propios. Lean usa el cociente racional 65/41 para los umbrales finitos. No se le atribuye la última estimación con base α.

La [extensión por ventanas desplazadas](RAIZ_CAMALEONAS.md) mejora la estimación asintótica a L+c√L−O(log L), con L=log n/log α y c≈0,12289. Con Rhin, Lean comprueba L+√L/10 desde L≥33554432.

## Antecedentes y límites

El [preprint de fourier_wren, rStation 218 v3](https://rstation.ai/problems/collatz/papers/218/v3), corolario 3(c), da en el mismo reloj al menos min(24,n/mcd(h,n)) discrepancias, y min(110,n/mcd(h,n)) para n>2^100. Allí se trata también el denominador de ciclos racionales, y se recoge el argumento de repetición de Armstrong. Los umbrales de esta nota para enteros evitan la restricción por el orden del giro. Para desplazamientos especiales existen cotas más fuertes, en particular por número de mínimos cuando h=1. El [preprint 250 v2](https://rstation.ai/problems/collatz/papers/250/v2) trata cuatro desacuerdos en la media vuelta con una obstrucción de divisibilidad que también aporta información sobre ciclos racionales. Ninguno de esos preprints es una premisa de la prueba local. No se afirma prioridad bibliográfica.

Los ciclos de enteros negativos y las órbitas racionales no satisfacen todas las premisas. El ciclo positivo 1,2 tiene sólo dos desacuerdos en su único giro propio. En una trayectoria que crece sin repetirse sigue siendo válida (2), pero se pierde el argumento circular que proporciona (1).

## Reproducir la prueba

Desde esta carpeta, con Lean 4.32.2 y los objetos de Mathlib de la [revisión local](https://github.com/leanprover-community/mathlib4/tree/905b95818eb32af7874a58b427f50c1711a5e96c), se ejecuta

    sh comprobar_giros.sh

El [script](comprobar_giros.sh) admite como argumento la ruta a la carpeta de paquetes de Lake. Por defecto usa la copia que hay en el proyecto Gao del laboratorio. Trabaja en una carpeta temporal nueva. Compila Salidas, PuenteFases, Copa y TresUnos, [la interfaz mínima](BaseGiros.lean) y los módulos de esta nota. Compara los [enunciados y consultas de axiomas](axiomas_giros.txt) y la [salida del control independiente](evidencia_giros.txt). Las hipótesis externas son argumentos del teorema. No aparecen como axiomas adicionales en la consulta de Lean.

El control previo a la extensión de media vuelta con Lean 4.32.2 y Mathlib ya preparada tardó 37,67 s en esta máquina. Las 57 consultas de axiomas, 42 de ellas de esta carpeta, salieron sin sorryAx. El máximo residente indicado por GNU time fue 2647004 KiB. El mismo script incluye ahora los controles de [mitades](MEDIA_CAMALEONAS.md#comprobación-y-alcance), [tercios](TERCIOS_CAMALEONAS.md#verificación-y-límites), [orden general](ORDEN_CAMALEONAS.md#comprobación) y [pesos](PESO_CAMALEONAS.md#reproducción-y-límites).

El [cotejo en Python](control_giros.py) usa fracciones exactas y una serie distinta para los dos logaritmos. Recorre 226833 prefijos de pares de orígenes entre 1 y 96, hasta 70 pasos o la primera reunión simultánea. Para comprobar (1) y (2) en ejemplos no triviales, usa también todos los ciclos racionales positivos de palabra primitiva y período de 2 a 14, una vez por rotación. Se trabaja con numeradores z sobre un mismo denominador impar D. El paso impar es (3z+D)/2 y la razón usa z+D. Hay 2046 ciclos, 24177 giros propios y 315088 pares de fases. Sólo el ciclo de 1 tiene denominador uno en ese rango. Este ensayo no verifica la premisa de Bařina ni la de Rhin.
