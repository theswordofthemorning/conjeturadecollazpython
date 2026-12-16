# Ratón, Leonas, Cigarras y Vicuñas · Frecuencia de las entradas derechas

16 de diciembre de 2026 · C83, B74 y A73 · [Inversa](ANTECEDENTES_Y.md) · [Control](CONTROL_DERECHAS.md) · [Evidencia](evidencia_derechas.txt)

Usamos T en positivos, con a/2 al par y (3a+1)/2 al impar, aun tras 1. Los índices de xⱼ=9j+2 e yₖ=81k+20 empiezan en cero. El primer regreso se mide en pasos de T hasta el primer x posterior. Se distinguen dos leyes uniformes.

## Un voto por origen

**El primer regreso desde yₖ es algún yₘ si y sólo si k está en una de estas seis clases disjuntas.**

| k módulo | 8 | 16 | 32 | 64 | 64 | 128 |
|---|---:|---:|---:|---:|---:|---:|
| Residuo | 3 | 7 | 8 | 24 | 28 | 60 |
| Casos en 128 índices | 16 | 8 | 4 | 2 | 2 | 1 |

Para verlo, retirar de yₖ tantos factores 4 como sea posible hasta un máximo de dos. Escribir yₖ=4ᵖa, a+1=2ʳu con u impar. Como en el [regreso total](REGRESO_TOTAL.md#construcción-directa), 36j+9=3ʳ⁺ᵇu, b∈{0,1} elegido para que el lado derecho sea 1 módulo 4. El destino es y si 81 divide a 36j+9. Para p≤1 se tiene ν₃(u)=1 y se pide r+b≥3. Esto equivale a a+1 divisible por 8 o congruente con 12 módulo 16. Para p=2 se tiene ν₃(u)=2 y se pide r+b≥2, es decir, a+1 divisible por 4 o congruente con 2 módulo 8.

En p=0 usar a=81k+20 con 4∤k. En p=1 poner k=4i y a=81i+5 con i distinto de 3 módulo 4. En p=2 poner k=16i+12 y a=81i+62. La sustitución da respectivamente las dos primeras clases, las dos siguientes y las dos últimas. [SeisClasesY.vuelve](SeisClasesY.lean) certifica el criterio para todo k. El conteo es 33/128 en cada bloque completo de 128.

## Un voto por destino

Ahora fijar e=ν₃(4j+1) y contar los j con cero, uno o dos antecedentes y. En 27·3ᵉ índices consecutivos hay 18 con esa valoración. Para cada unidad Q módulo 27 hay exactamente una solución de 4j+1≡3ᵉ·2⁻ᵉQ módulo 27·3ᵉ, interpretando la inversa de 2ᵉ módulo 27. En las [seis ecuaciones](ANTECEDENTES_Y.md#seis-ecuaciones), la fila con 5 módulo 9 se habilita sólo desde e=1 y afecta a tres unidades adicionales.

| Condición sobre j | Ninguno | Uno | Dos |
|---|---:|---:|---:|
| e=0, por 18 | 12 | 5 | 1 |
| e≥1 fijo, por 18 | 9 | 8 | 1 |
| Todos los j, densidad natural | 11/18 | 1/3 | 1/18 |
| j=9m+2, densidad en m | 1/2 | 4/9 | 1/18 |

La tercera fila usa que e=0 tiene densidad 2/3 y que la cola e≥B tiene densidad 3⁻ᴮ. En la última fila 4j+1=9(4m+1), por lo que e=E+2 con E=ν₃(4m+1). Para E fijo basta el período 27·3ᴱ en m, ahora con Q=2ᴱ⁺²(4m+1)/3ᴱ. Restringir m a cualquier clase módulo 2ᵗ no altera la proporción, porque el período es impar. La misma cota de cola justifica pasar al límite.

Estas densidades por destino son una prueba escrita. Ni la uniformidad en k ni la de j o m se presupone para los [apoyos perdidos](INTERNOS_Y.md), seleccionados por toda una componente y un plazo.
