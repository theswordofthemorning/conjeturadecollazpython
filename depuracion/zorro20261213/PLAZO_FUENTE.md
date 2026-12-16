# Ratón, Leonas, Cigarras y Vicuñas · Alcance de seis quintos

16 de diciembre de 2026 · C75, B66 y A65 · [Reloj propio](RELOJ_FUENTE.md) · [Evidencia](evidencia_reloj_fuente.txt) · [Controles](APOYO_OMITIDO.md#reproducción)

## El máximo propio

Tomar h≥0 entero, L=2ʰ⁺¹, ambos lados xₖ=9k+2 e yₖ=81k+20 de 0≤k<L y el mapa T de la [fecha propia](RELOJ_FUENTE.md#la-fecha-exacta). Para el índice distinguido l, su [código](INDUCCION_IMPARES.md) es V(l)=2⌊l/9⌋+1 si l≡2 módulo 9 y 2l en otro caso. Un terminal s>1 está representado dentro del rango si V(l)<2L.

El máximo D(h) de d=ν₂(s+1)−2 entre los representados es el siguiente. Las filas se aplican por orden.

| Condición | D(h) |
|---|---:|
| h≡11, 12 o 13 módulo 18 | 18⌊h/18⌋+15 |
| h par o h≡1 módulo 18 | h+1 |
| Otras alturas | h |

En efecto, s+1=2^(d+2)v≤54L, así que d≤h+4. Si d≥h+1, v impar es a lo sumo 13. Para x con l<L, s+1≤6L fuerza v=1. En la representación derecha, s+1 vale 27k+7 o 54k+14. En el primer caso v≤6. Si d≥h+2 quedan sólo los casos derechos con v≤3 o v≤6 respectivamente.

Se exige 3^(d+2)v≡3 módulo 4. Al comprobar los 18 residuos de d para esos v, con s+1 congruente a 7 o 14 módulo 27 en las ramas derechas, sale que d>h exige d impar o d≡2 módulo 18. Si d≥h+2 se necesita d≡15 módulo 18. Los períodos usados se justifican por 2¹⁸≡1 módulo 27 y 3¹⁸≡1 módulo 4. [TechoFuente.tabla y techo](TechoFuente.lean) prueban las cotas.

Para d=D(h) impar y d≤h+1 se toma v=1. El número s=2^(d+2)−1 cumple s≡7 módulo 12, F(s)≡3 módulo 4 y l=(s−1)/6<L. Para d≡15 módulo 18 y d≤h+4, el mismo v permite s+1≡14 módulo 54 y s+1≤54L. Para h≡1 módulo 18 se usa v=11, d=h+1, de nuevo con s+1≡14 módulo 54 y s+1≤54L. En ambos casos existe yₖ con k<L. [MaximoFuente.alcanza](MaximoFuente.lean) certifica la igualdad.

## Activación global al plazo de seis quintos

**A H=⌊6h/5⌋, todas las flechas de terminales representados s>1 están activas en la red completa si y sólo si h no pertenece a {0,1,2,4,11,12}.** La suficiencia sigue de D(h)≤H. Para la necesidad hay que excluir visitas de cualquier otro lado y por cualquier ruta de bajada. La tabla da testigos con su propio código.

| h | H | V(l) | s | d | c ausente |
|---|---:|---:|---:|---:|---:|
| 0 | 0 | 2 | 7 | 1 | 17 |
| 1 | 1 | 7 | 175 | 2 | 593 |
| 2 | 2 | 10 | 31 | 3 | 161 |
| 4 | 4 | 42 | 127 | 5 | 1457 |
| 11 | 13 | 4855 | 131071 | 15 | 86093441 |
| 12 | 14 | 4855 | 131071 | 15 | 86093441 |

Para las primeras cuatro filas [PlazoFuente](PlazoFuente.lean) comprueba un conjunto mayor de rutas, permitiendo siempre la división entera por dos. Agotar la profundidad sin haber bajado de c hace fallar la comprobación. La decisión finita se verifica en el núcleo de Lean.

Para las últimas dos basta h=12. Si a es cualquier lado, 2ⁱ(Tⁱa+1)≤3ⁱ(a+1) descarta i≤12. Para i=13 o 14 se cumple una disyunción. O bien a+1=2ⁱu y Tⁱa+1=3ⁱu, o bien 3·2ⁱ(Tⁱa+1)≤3ⁱ(a+2). Se prueba por inducción, aplicando la cota ordinaria tras un primer paso par. La segunda posibilidad da Tⁱa<c. En la primera, para yₖ y k<8192 se exige 2ⁱu≡21 módulo 81 y 2ⁱu<81·8192, lo que da u=24 o 12, respectivamente. Para xₖ basta su tamaño. [BordeFuente.doce](BordeFuente.lean) prueba la ausencia y [PlazoFuente.criterio](PlazoFuente.lean) cierra la equivalencia. No se afirma que el mínimo plazo global sea D(h) para cualquier h.

## Consecuencia para los sumideros

Si H≥D(h), cada sumidero s>1 tiene l≥L, y si l≡2 módulo 9 tiene l≥9L+2. En particular vale para h≥13 con el plazo de seis quintos. [MaximoFuente.exterior](MaximoFuente.lean) usa la ausencia de la flecha. Otros valores no representados pueden tener flecha activa.

En las tablas de [elegidos pendientes](APOYO_OMITIDO.md#conteo-por-código), 33 336 de 33 336 y 62 522 de 62 522 sumideros quedan fuera en h=20 y 21. A h=12, H=12 de la medición histórica, 367 de 368 quedan fuera. El interior es 32767, de código 10922 y d=13. Ese H histórico difiere del plazo 14 del teorema. Ni la activación de todas las fuentes representadas ni la exterioridad de los sumideros prueban descenso o excluyen ciclos.
