# Perdices. ¿Se puede promediar sin salir de una sola órbita?

**Sí hay familias dentro de una misma órbita.** La más inmediata consiste en tomar todos sus prefijos y mirar el entero que acumula los «+1». En cualquier semilla impar, dos actualizaciones impares consecutivas de ese entero tienen **mcd exactamente uno**, aunque haya muchas divisiones entre ambas. Por tanto, aquí podemos identificar exactamente qué multiplicidad común acumula una cadena de prefijos.

La nota de Alpöge señala el coste por eslabón y el promedio adicional entre caracteres de Hecke en sus pasos 14 y 15. El extracto aportado incluye además reconstrucciones de terceros que explican la divisibilidad y la comparación con el tamaño. Para este ensayo sólo se usa su pregunta metodológica. La identidad de Collatz de abajo es independiente de la hipótesis de Riemann y de la validación de su prueba. [Nota original, p. 4](https://alpo.ge/remark.pdf) · [Ensayo de noviembre](EXPLORACION.md#8-resultado-de-la-propuesta-b-22-11).

## Familia 1. Los prefijos tienen una obstrucción exacta

Fije un entero positivo n, xₖ=Tᵏ(n) en el mapa abreviado, y Sₖ el número de entradas impares antes de k. Defina Bₖ por

    2ᵏ xₖ = 3^Sₖ n + Bₖ.

Aquí Bₖ designa un **entero aditivo**, distinto del producto corrector ρ de Pandas. Desde B₀=0, un paso par lo conserva. Un paso impar en la fecha j lo cambia a 3Bⱼ+2ʲ. Sea r=v₂(n), fecha de la primera entrada impar. El primer aditivo positivo es 2ʳ. En cada paso impar posterior j>r, Bⱼ/2ʳ es impar y se le aplica u↦3u+2^(j−r), que sigue siendo impar. Luego, para cualesquiera dos actualizaciones impares consecutivas, con valores positivos B y B′,

    mcd(B,B′) = mcd(B,3B+2ʲ) = mcd(B,2ʲ) = 2ʳ.

Esto sigue valiendo al quitar cualquier número de prefijos iniciales. En una semilla impar, r=0. Por ejemplo, para n=15 los primeros cuatro aditivos positivos son 1, 5, 19 y 65. Todos los mcd adyacentes valen 1. La coprimalidad de los aditivos normalizados tras cualquier lista de salidas está verificada en [Lean](PrefijosUnaOrbita.lean). Su interpretación orbital usa la identidad afín y la recurrencia escrita arriba.

### Cuánto cuesta saltarse actualizaciones para ganar multiplicidad

Para una ventana posterior al primer impar, entre los relojes k y k+h, sean s el número de impares y A el aditivo de su palabra, contado desde el inicio de la ventana. Si Cₖ=Bₖ/2ʳ, la composición da Cₖ₊ₕ=3ˢCₖ+2^(k−r)A. Como Cₖ es impar,

    mcd(Cₖ,Cₖ₊ₕ) = mcd(Cₖ,A).

Si la ventana contiene un impar, 0<A≤3ʰ−2ʰ<3ʰ. La cota superior sigue por inducción: un bit par conserva A y uno impar lo reemplaza por 3A+2ʰ. Por tanto, cualquier divisor común D cumple D<3ʰ. Esto permite medir el coste de una cadena de multiplicidades **en una sola órbita**. Suponga que para un primo fijo p y tiempos crecientes k₁,…,kₘ se exige pⁱ|Cₖᵢ, con al menos una nueva salida impar entre cada par. Entonces pⁱ divide ambos términos de la pareja i,i+1 y

    kₘ−k₁ > (log p / log 3)·m(m−1)/2,       m≥2.

Con una longitud total L, así sólo caben O(√L) incrementos de valoración. Para los propios primos 2 y 3 el obstáculo es más fuerte: Cₖ es impar y tras cada actualización impar es congruente a una potencia de 2 módulo 3. Ninguna valoración positiva en esos dos primos puede acumularse en Cₖ. El argumento mide una cadena en estos aditivos, con el mismo primo y actualizaciones reales. No estima las alturas de otros objetos auxiliares. Lean comprueba la igualdad de mcd, la cota de altura por inducción en cualquier palabra y la desigualdad D<3ʰ para las dos entradas de la recurrencia. La suma de las separaciones tiene prueba escrita.

## Familia 2. Ventanas distintas de la misma trayectoria

En una órbita inyectiva, agrupe los tiempos i en que aparece una misma palabra W de L paridades, con s impares. Los estados de partida pertenecen a una clase módulo 2ᴸ. Para dos de ellos, ordenados por su valor, hay un entero h>0 tal que

    xⱼ−xᵢ=2ᴸh,       xⱼ₊ᴸ−xᵢ₊ᴸ=3ˢh.

Ambas igualdades proceden de restar las fórmulas afines con W común. Si hay d apariciones, los determinantes de Vandermonde de las salidas y las entradas están en razón exacta (3ˢ/2ᴸ)^(d(d−1)/2). Toda potencia que se gana en las diferencias de las salidas aparece en su tamaño real en esa misma identidad. Esto da una condición comprobable en **una** órbita: las d entradas distintas ocupan un intervalo de anchura al menos (d−1)2ᴸ y las salidas uno de anchura al menos (d−1)3ˢ. Falta una cota superior independiente para alguna de esas anchuras en una hipotética fuga.

El déficit de noviembre, de orden 2^(0,95L), procedía de imponer por separado una condición por cada palabra expansiva. Los prefijos y las ventanas anteriores sí mantienen fija la semilla. Sin embargo, en los primeros el mcd se estabiliza inmediatamente; en las segundas la ganancia de divisibilidad ya está contabilizada en la escala real. Esto descarta estos **dos** candidatos concretos a un promedio. Una relación común que compare *palabras diferentes* con control de altura sigue abierta. La cota ρ<19/16 de Pandas controla el tamaño relativo de cada trayectoria y la condición necesaria Pₖ>16/19 desde un mínimo de fuga. Por sí sola deja sin controlar la distancia entre las ventanas. [Pandas–Colisiones](../revision20261209/PANDAS_FUGA.md).

[Contraste con enteros y salida de Lean](evidencia_multiplicidad_una_orbita.txt).

Las [ventanas móviles de una órbita](VENTANAS_DE_UNA_ORBITA.md) miden cuánto dura un factor incluso al cambiar de palabra y dan una cota de tamaño al enlazar con Pandas.

La [diferencia entre dos valores](DIVISORES_DE_UNA_DIFERENCIA.md) permite variar los testigos de cada primo manteniendo fijo el entero comparado, como sugiere la exposición de Rubinstein.
