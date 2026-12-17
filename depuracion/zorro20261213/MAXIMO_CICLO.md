# Ratón, Leonas, Cigarras y Vicuñas · El máximo del ciclo en 20 módulo 27

17 de diciembre de 2026 · C170, B161 y A160 · [Cierre](CIERRE_TECHO.md) · [Evidencia](evidencia_maximo_ciclo.txt)

Sea T(a)=a/2 en los pares y (3a+1)/2 en los impares positivos, incluso tras 1. Escribir zₙ=27n+20 para n≥0. **Cada ciclo de T ajeno al 1 contiene al menos un valor de esta forma. El máximo de esos valores es zₙ si y sólo si sₙ y 18n+13 están conectados por las bajadas e inversas bajo 24n+16 y el ciclo es el de zₙ.** En consecuencia hay biyección entre cierres y ciclos, sin contar rotaciones ni múltiplos del período.

## Cotas para la componente

Para el cierre de índice n se toma M=24n+17 y m el mínimo de la componente de exceso recién creada. Si a+1=2ʳv con v impar, poner F(a)=3ʳv. A cada a de la componente se le aplica al menos una de las siguientes condiciones sobre F=F(a).

- F≤36n+27.
- F≡9 módulo 36 y F≤54n+41.
- F=108k+81 con 0≤k≤n.

Para a par o a≡1 módulo 4 basta la primera. Para a≡3 y F≡3 módulo 4, toda la bajada conserva F hasta una fuente sₖ activa. Así F=36k+27 con k≤n. Si F≡1 módulo 4, V da b=⌊a/2⌋ con F=3F(b) y F(b)≡3 módulo 4. Para b≡1 módulo 4 se usa F(b)=3(b+1)/2. Para b≡3 aparece el triple del valor de una fuente activa. Véase [PicosTecho](PicosTecho.lean).

En la órbita entera de m se admite además un cuarto caso para el valor x observado, x=54k+40 con k≤n. El paso impar conserva F. El paso par desde la primera clase vuelve bajo M, donde la hoja e del iterado garantiza pertenencia a la componente. Desde la segunda clase el paso deja un par con F pequeño. Desde la tercera deja 54k+40. El paso siguiente da zₖ, que tiene la misma hoja inicial que 18k+13 por prioridad R y el mismo F. El vértice 18k+13 queda bajo M y en la componente por su hoja.

El mínimo m visita zₙ por la conexión bajo M−1. [CotaCiclo](CotaCiclo.lean) da la regla para toda la órbita desde zₙ. En particular ningún valor supera 4zₙ. Un pico par precedido por un impar que rebase 36n+26 es 8 módulo 36 y a lo sumo 54n+40, o vale 108k+80 con k≤n.

## Determinación del índice

Se tiene exactamente

    T²(y)=27k+20   ⇔   y=36k+26 o y=108k+80.

En ambos casos y es par y F(y)=y+1. La regla anterior fuerza k≤n. En una órbita periódica siempre se pueden tomar dos pasos previos, también para las dos primeras fechas, repitiendo el período. Esto demuestra la maximalidad.

En sentido inverso, todo ciclo cabe bajo algún techo, genera exceso y por [CierreTecho](CierreTecho.lean) su componente contiene un dₙ de cierre. Las órbitas se encuentran y zₙ es periódico, por lo que pertenece a ese ciclo. [MaximoCiclo](MaximoCiclo.lean) prueba existencia, caracterización y unicidad. El [detector de componentes](DETECTOR_TECHO.md) extiende el uso de las dos preimágenes a órbitas arbitrarias.

## Control independiente

    python3 -B control_maximo_ciclo.py --hasta 65535 --fechas 0 1 2 4 8 16 32 64

El [control](control_maximo_ciclo.py) recorre los dos pasos ordinarios para las 65536 primeras marcas y verifica 131072 antecedentes. En las órbitas desde esas marcas, hasta la fecha 64 inclusive, 13106 superan 4zₙ, 27793 visitan una marca mayor y 27830 incumplen la regla que incluye los cuatro casos. El cálculo de F mira la racha desde la fecha examinada, que puede prolongarse más allá de 64. Al añadir los que ya llegaron a 1 se excluyen en total 40646 candidatos. Las categorías se solapan. La [medición](evidencia_maximo_ciclo.txt) no estima la probabilidad de que exista un ciclo.
