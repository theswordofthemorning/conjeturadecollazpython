# Murciélagas · Las marcas de Mersenne

[Ratón](RATON.md) · [Camaleonas](CAMALEONAS.md) · [Tritonas](TRITONAS.md)

Trabajamos sobre positivos con el atajo T(x)=x/2 en pares y (3x+1)/2 en impares. Escribimos M(e)=2^e−1 para e≥1. En el bloque b≥1, M(2b−1) y M(2b) pasan por U(b)=(9^b−1)/8 tres pasos después de sus respectivas cimas.

**Un encuentro puede llegar muy tarde.** Para 7093 y 7094, el [primer sitio compartido con algún exponente de 1 a 7092](MAS_DEL_DOBLE.md#el-primer-encuentro-del-ejemplo) es 470. Desde cada cima transcurren 54349 pasos de T hasta 470 y otros 82 hasta la primera visita a 1. Entre los anteriores, sólo 23 y 24 visitan 470. Es un cálculo finito.

## Dos clases de encuentro

Contando ahora desde U(b), sea sₜ el número de entradas impares en los pasos 0,…,t−1. El reloj sigue después de 1. La marca es el par (Tᵗ U(b),2b+sₜ). Dos índices pertenecen a la misma clase si coinciden sus marcas a una fecha común. Cada [clase es finita](CLASES_DE_MARCA.md) y su menor índice se llama principal. Hay infinitos principales. Los índices 12 y 3547 del ejemplo son principales distintos aunque sus recorridos se crucen en 470.

**Todos los Mersenne positivos llegan a 1 si y sólo si cada principal b>1 visita un valor común con algún principal menor, admitiendo tiempos distintos.** La [reducción en Lean](Representantes.lean) deja abierta la existencia general de esas citas. La conclusión se restringe a los Mersenne.

Para seguir la investigación están las [marcas nuevas](NUEVAS_MARCAS.md), las [fechas](FECHAS_DE_MARCA.md), los [desfases](DESFASES_DE_MARCA.md), las [paridades de entrada](PARIDADES_DE_ENTRADA.md) y la [densidad de entradas](DENSIDAD_DE_ENTRADA.md).
