# Ratón, Leonas, Cigarras y Vicuñas · Longitud por la cola binomial

17 de diciembre de 2026 · C175, B166 y A165 · [Primera cota](LONGITUD_ACOTADA.md) · [Evidencia](evidencia_longitud_binomial.txt)

T(a)=a/2 en los pares y (3a+1)/2 en los impares positivos, prolongado tras 1. Tomar un tramo de n valores distintos xᵢ=Tⁱ(x) con 0≤i<n y xᵢ<N=2ʰ. Para el caso n=0 suponer también 0<x<N. Sean h,q naturales con 3^q≤2ʰ. Definir

    C(h,q) = Σ_{w=q}^h (w+1−q)·binom(h,w),
    L₁(h,q) = 3h² + C(h,q).

**Entonces n≤L₁(h,q).** Con p=log₃ 2, q=⌊ph⌋ y β=H₂(p)≈0,94995552718833 se obtiene O(X^β/√log X) para cualquier tramo de valores positivos distintos hasta X. La [cota por prefijos](LONGITUD_PREFIJOS.md) gana otro factor logarítmico.

## El efecto acumulado del término aditivo

Sea W la cantidad de impares entre las n entradas. Usar 2T(a)≤3^(a mod 2)·(a+1) y multiplicar. Al cancelar los valores intermedios se obtiene

    2ⁿ xₙ ≤ 3^W x ∏_{i<n} (xᵢ+1)/xᵢ ≤ 3^W x N.

En el producto todos los factores son mayores que 1 y los índices son distintos en [1,N). Al completarlos hasta ese intervalo el producto vale N. No se requiere xₙ<N. [ProductoOrbita](ProductoOrbita.lean) demuestra esta desigualdad de productos por inducción sobre el corte sin usar fracciones.

Como xₙ≥1 y x<N resulta 2ⁿ≤3^W N². Elevar a h y usar 3^q≤2ʰ y 2≤3 da

    qn ≤ hW + 2h².

## Cargos por ventana

Escribir wᵢ para el número de impares en las h entradas desde xᵢ, permitiendo continuar tras el final del tramo. Se cumple hW≤Σ wᵢ+h². En cada uno de los h desplazamientos de la ventana se pierden a lo sumo h de las entradas originales. [BalanceImpares](BalanceImpares.lean) prueba ambas comparaciones.

Cargar a cada comienzo max(0,wᵢ+1−q). Como wᵢ+1≤q+max(0,wᵢ+1−q), se deduce

    n ≤ 3h² + Σ_{i<n} max(0,wᵢ+1−q).

Al completar todos los orígenes en [0,N) la suma de cargos sólo crece. Usar T(0)=0 en esa suma auxiliar. En cualquier progresión de paso impar y longitud 2ʰ, cada palabra de paridad aparece una vez. Esto se comprueba separando los parámetros pares e impares y aplicando T. Las dos nuevas progresiones tienen paso impar. [SumaBinomial](SumaBinomial.lean) formaliza la identidad de sumas para cualquier función del número de impares. [LongitudBinomial](LongitudBinomial.lean) concluye la cota.

## Exponente y conexión bajo M

Elegir el menor h con X<2ʰ y el mayor q con 3^q≤2ʰ. Para h grande, a partir de q la razón entre dos coeficientes binomiales consecutivos es a lo sumo ρ para una constante (1−p)/p<ρ<1. Así C(h,q)≤binom(h,q)·Σ_{j≥0}(j+1)ρʲ. Por Stirling, binom(h,q)=O(2^(hβ)/√h), donde H₂(p)=−p log₂ p−(1−p)log₂(1−p). Esto prueba el orden anunciado por escrito. El exponente coincide con el de [los fallos de prefijo](PREFIJO_IMPAR.md), aunque aquí se cuenta la longitud de una sola órbita bajo una cota.

Para la [decisión de conexión](RED_FINITA.md), elegir el menor h con 9(M+1)≤2·2ʰ. [PlazoBinomial](PlazoBinomial.lean) permite reemplazar L por L₁ y J por L₁+h, ya sin exigir h múltiplo de ocho. La [herramienta](red_finita.py) calcula q por potencias enteras, busca el primer evento o repetición y usa el nuevo plazo como límite de seguridad. El número efectivo de pasos puede ser mucho menor.

## Contraste

    python3 -B control_longitud_binomial.py --anchos 0 1 2 4 8 12 16 --bordes 256 --techos 16 128 65536 1000000 1125899906842624

El [control](control_longitud_binomial.py) calcula hasta la primera repetición o salida de [1,2ʰ) desde cada origen. Para h=16 la longitud máxima es 142, alcanzada por primera vez en 47958, con cota 25915. Para M=65536 se usa h=19 y el plazo de búsqueda de eventos pasa de 1007091444 a 331920. Se comprobaron además 756 bordes y se repitió el [contraste de particiones](evidencia_red_finita.txt).
