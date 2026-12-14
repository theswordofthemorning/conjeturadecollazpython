# Tritonas · El encuentro con el triple

[Ratón](RATON.md) · [Camaleonas](CAMALEONAS.md) · [Murciélagas](MURCIELAGAS.md)

En los positivos usamos T(x)=x/2 en pares y (3x+1)/2 en impares. Escribimos x∼y cuando Tⁱ(x)=Tʲ(y) para algunos i,j≥0 independientes.

**Collatz equivale a n∼3n para cada n positivo.** Basta pedirlo para impares porque se puede dividir ambos miembros por la misma potencia de dos. La [prueba en Lean](EscalaTres.lean) da un menor en cada caso. El último de la [tabla de descenso](LEY_POSITIVA.md) es n≡7 módulo 12. Entonces m=(2n+1)/3 es menor y T²(n)=T³(9m). Aplicando dos veces la hipótesis del triple se obtiene 9m∼m.

[La fórmula y la copa del árbol](COPA_TRITONAS.md) revisa las 404 filas del factor 729. En las once cuya primera petición tiene un parámetro menor, Conejas permite localizar el encuentro que ya está garantizado. Seis admiten además una visita directa de un menor en uno o tres pasos.

## El otro vecino

[Roy Burson, versión 2 de 2020](https://arxiv.org/pdf/1906.10566#page=1), propone como suficiente n∼3n+2 para todo impar n con el mapa clásico. Ese mapa envía el impar a 3n+1. Suprimir la división intermedia del reloj conserva la relación de encuentro, como se explica en [Ratón](RATON.md). Por eso las dos preguntas comparan 3n+1 con su vecino de la derecha en Burson y con el de la izquierda en Tritonas. La prueba de Tritonas es independiente de ese antecedente. La fase 3 vuelve al [vecino derecho](../zorro20261213/INTERCAMBIOS.md) y mide cómo cambia el tamaño de la pregunta al intercambiar el par.

Por ejemplo, para n=7 y reloj **clásico**, 21 pasa por 64, 32 y 16. El 22 pasa por 11, 34, 17, 52, 26, 13, 40, 20, 10, 5 y 16. El 23 pasa por 70, 35, 106, 53, 160, 80 y 40. Se ven los encuentros en 16 y en 40.

## Dónde se concentra la pregunta

La [reducción a 729](NUCLEO_POSITIVO.md) da otro criterio equivalente. Basta t∼729t para todo t=18k+4 con k≥0. La [prueba de un bit](FRECUENCIA_NUCLEO.md) acota los relojes después de cambiar una cifra alta de t en los índices pendientes. Las equivalencias están demostradas. Dar esos encuentros en toda la progresión sigue abierto.
