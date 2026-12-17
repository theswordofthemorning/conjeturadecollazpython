# Ratón, Leonas, Cigarras y Vicuñas · El tercer precio cruza la mitad

17 de diciembre de 2026 · C229, B220 y A219 · [Dos precios](DOS_PRECIOS.md) · [Evidencia](evidencia_tercer_precio.txt)

Mantener T(x)=x/2 en pares y (3x+1)/2 en impares positivos y el precio H del primer techo P,D,R,V que permite llegar a un entero menor. Para n≥0 sean cₙ=24n+17, M=cₙ−1, pₙ=16n+11, dₙ=18n+13. Un índice es bueno si su residuo módulo 9 está en {1,2,4,5,7}.

## Clasificación exacta

Añadir una tercera familia a las dos [ya verificadas](DOS_PRECIOS.md).

| Condición por orden | Mínimo perdido m | Igualdad con H=cₙ |
|---|---:|---:|
| dₙ terminal | dₙ | 3H=4m−1 |
| dₙ no terminal y n bueno | pₙ | 2H=3m+1 |
| dₙ no terminal, n≡8 mod 9 y k=(8n−1)/9 bueno | pₖ | 16H=27m+23 |

En las tres familias H/m<17/10. Fuera de ellas, si se pierde m,

    4m≤54n+40,     16m≤9H+7,     H/m≥23/13.

La última frontera se alcanza en n=6, m=91. El límite inferior asintótico fuera de las tres es al menos 16/9. Las fórmulas incluyen los índices pequeños y dejan abierta la existencia de cierres.

**Prueba.** Supóngase n≡8 mod 9. Entonces pₙ=dₖ y cₖ ya cabe en M. Si k es bueno, la componente de pₙ en M está formada por

    dₖ, cₖ, pₖ y, si es entero, t=(4pₖ−1)/3.

En efecto, dₖ=pₙ y pₖ son terminales. Desde cₖ se baja por D y R a dₖ y pₖ. No cabe V porque F(cₖ)=36k+27. El eventual t es 1 módulo 4, tiene F=2pₖ+1 y no admite R al ser k bueno. Sólo baja por D a pₖ. Al invertir las cuatro reglas en estos vértices, todos los predecesores que caben en M ya están en la lista. [PuentePrecio](PuentePrecio.lean) comprueba esta invariancia y el camino que une los dos terminales. El mínimo es pₖ=(128n+83)/9. Si dₙ no es terminal, su mínimo b cumple 4b≤54n+40 y es estrictamente inferior a pₖ. Esto demuestra la tercera regla.

Si k no es bueno, bajo cₖ−1 el mínimo a′ de pₖ cumple 9a′≤128k+83 por la cota previa de la rama R. Como se alcanza pₖ desde pₙ bajo M, el mínimo a de pₙ cumple 81a≤1024n+619. La misma desigualdad vale si n es múltiplo de 3, usando a≤(32n+21)/3. Junto a la cota de b resulta 4máx(a,b)≤54n+40. [TercerPrecio](TercerPrecio.lean) verifica ambos casos.

Para n≥6 la última cota da 23m≤13cₙ. Por debajo de seis quedan sólo n=0,3 y m es impar, lo que basta. [CortePrecio](CortePrecio.lean) formaliza la separación y la equivalencia exacta de la tabla con tener una pérdida de razón inferior a 23/13.

## Masas

La tercera condición ternaria elige los residuos 8,26,35,53,62 módulo 81. El factor por dₙ no terminal es 3/4 por [la cuenta binaria](DOS_PRECIOS.md). La frecuencia entre activaciones es 5/108 y el error en N índices es O(log(2N)). En la [ley del terminal](RAZON_PRECIO.md) la masa en 27/16 es (27/32)(5/108)=5/128. La masa de los tres átomos es 23/48+5/128=199/384. Para H/m≤27/16 en la muestra el límite sigue siendo 23/48 porque 16H−27m=23 en la tercera familia.

El [control](control_tercer_precio.py) encuentra 9260 casos de la tercera familia en las primeras 200000 activaciones. Coteja ambas componentes con la red completa hasta n=16384, incluido el caso de igualdad en 23/13. Las masas se deducen por escrito.
