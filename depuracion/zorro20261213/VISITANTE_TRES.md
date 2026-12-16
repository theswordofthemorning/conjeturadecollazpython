# Ratón, Leonas, Cigarras y Vicuñas · Tres pasos del visitante

16 de diciembre de 2026 · [Visita directa](CRIBA_IZQUIERDA.md) · [Período en Lean](PeriodoFiltroTres.lean) · [Restos binarios](restos_visitante_20261216.txt) · [Evidencia](evidencia_visitante_tres.txt) · [Plazo de 6h/5](TRES_CLASES_IZQUIERDA.md)

**En veinte pasos del extremo izquierdo y tres del visitante, exactamente 99 238 clases de índices positivos por período de 28 311 552 evitan el contacto.** Para ampliar el primer reloj hay una regla de intervalo. Basta conservar las dos puntas en cada progresión binaria de ausencias y la condición ternaria que se detalla abajo.

## Los dos relojes

En enteros positivos, T(n) vale n/2 si n es par y (3n+1)/2 si es impar. La iteración continúa después de 1. Sean xₖ=9k+2, yₖ=81k+20, k≥0. Denotamos por C(k,H,J) la existencia de

    Tⁱ(xₖ) = Tʲ(b),   b ∈ {xₗ,yₗ},   0≤l<k,   0≤i≤H,   0≤j≤J.

Los relojes son independientes y ambos incluyen cero. El [caso J=0](CRIBA_IZQUIERDA.md#criterio-exacto) da la visita directa. El caso J=H da el contacto usado en la [inducción simultánea](INDUCCION_AISLADAS.md).

Para cualquier fecha j del visitante, poner q=2ʲ, l=qv+s, 0≤s<q. Para (m,c) igual a (9,2) u (81,20), la [traslación por paridades](ProgresionesVisitante.lean) da

    Tʲ(ml+c) = A v + B,   B = Tʲ(ms+c),   A = m·3ʷ.

Aquí w cuenta las entradas impares de los j pasos desde ms+c. Un sitio z admite esa fila (q,s,A,B) si y sólo si z=Av+B y qv+s<k para algún v≥0. En J=3 hay 30 filas. Como 9 divide A, basta elegir el [grupo con B≡z módulo 9](SelectorTres.lean).

## Criterio exacto

Sea P(k) la conjunción de estas condiciones

- k módulo 9 evita 2 y 8. Su resto módulo 27 evita 4 y 15.
- Si k≡14 módulo 16, su resto módulo 27 pertenece a {7,13,22,25}.

Para todo k>0, con R la [lista de 5227 restos](restos_visitante_20261216.txt), se cumple

    ¬C(k,20,3)  ↔  P(k) y k mod 2²⁰ ∈ R.

La primera condición se exige ya en i=0. Para los cuatro residuos excluidos sirven, en orden, las filas (1,0,81,20), (8,7,81,74), (8,1,243,38) y (4,2,243,137). La segunda condición se obtiene en i=4. Si k=16t+14, se tiene T⁴(xₖ)=9t+8. Al separar t módulo 27 las filas disponibles cubren todos los restos que pasan la primera condición salvo los cuatro indicados para k. [SelectorTres](SelectorTres.lean) verifica los testigos y el índice estricto.

Para la suficiencia, en la fecha i escribir k=r+Mt con M=2ⁱ y 0≤r<M. Entonces Tⁱ(xₖ)=at+b donde b=Tⁱ(9r+2) y a=9·3ʷ con w igual al peso de los i pasos desde 9r+2. El [árbol](FiltroTres.lean) usa dos pruebas por fila.

1. Si A divide a y b mod A=B, el parámetro del visitante es v=(a/A)t+⌊b/A⌋. La desigualdad qv+s<k vale para toda la rama cuando q(a/A)≤M y q⌊b/A⌋+s<r. También vale si ambos términos constantes son cero y la pendiente es estrictamente menor, pues k>0 exige t>0.
2. La fila es imposible si A divide a y b no coincide con B módulo A. También lo es cuando qa≥AM y qb+As≥Ar+qB. En los demás casos, para cada u=t mod 27 compatible con la primera condición de P, se exige au+b distinto de B módulo mcd(27a,A). Si 16 divide M y r≡14 módulo 16 se puede imponer además la segunda condición de P al elegir u. La igualdad con un visitante implicaría la congruencia descartada.

Una fila universal corta la rama. Si todas son imposibles, se pasa al bit siguiente o se guarda el resto al llegar a i=20. Un caso sin decidir invalidaría el certificado. La [tabla](TablaFiltroTres.lean) y su [validación](ValidarFiltroTres.lean) demuestran que se decide todo el árbol. El [inventario](RestosFiltroTres.lean) prueba la equivalencia, la ausencia de repetidos y los tamaños. Hay 5222 restos ordinarios y cinco con r≡14 módulo 16. Al recorrer 27 levantamientos de cada uno, P admite respectivamente 19 y cuatro. Así [el período](PeriodoFiltroTres.lean) tiene

    5222·19 + 5·4 = 99 238 clases módulo 27·2²⁰.

No se requiere que ese período sea mínimo. Para las [raíces de las ganancias](CRIBA_IZQUIERDA.md#aplicación-a-las-raíces), la misma inyección permite sustituir el filtro de fecha cero por este conjunto, conservando l<B y A≤12l+3. Es una deducción escrita y sigue admitiendo raíces anteriores a la franja.

## Intervalos

Más generalmente, partir de Mk+B positivo, con M,B naturales, y comparar los pasos L≤i≤H con visitantes de fecha j≤J. En la progresión kᵤ=k+2ᴴDu, si w es el peso de los L primeros pasos desde Mk+B y

    81·3ᴶ divide M·3ʷ·D,

la ausencia de contactos en k₀ y kᵥ implica la ausencia para cada entero 0≤u≤v. Sirven siempre D=3^(J+2) para x y D=3^J para y.

En efecto, para cada fila se tiene 0≤B_fila<A. Se parte de ms+c<m·2ʲ y en cada paso se reduce en uno el exponente de 2 y se multiplica el coeficiente por 3 si la entrada es impar. Además A divide 81·3ᴶ. En la fecha i la pendiente respecto de u es M·2^(H−i)·3^pesoᵢ·D, divisible por A. Si una fila da contacto en algún u, su congruencia vale en todo el intervalo. El parámetro v de esa fila es afín y no negativo desde u=0, por el límite sobre B_fila. La desigualdad estricta entre índices es lineal y si vale dentro, vale en al menos un extremo. Esto prueba la [regla de intervalo](IntervaloVisitantes.lean).

Para J=3, desde L=20 basta D=1 en x cuando se ha evitado la visita directa hasta 20. En las siete clases posibles [hay al menos cinco impares](ContinuarFiltroTres.lean) hasta entonces, por lo que 81·3³ divide 9·3ʷ. Por tanto, si k>0, H≥20, y ni k ni k+2ᴴv tienen contacto con relojes (H,3),

    ¬C(k+2ᴴu,H,3)  ↔  P(k+2ᴴu)       para 0≤u≤v.

Las fechas tempranas quedan decididas por el resto binario común y P. El argumento no asegura la existencia de las puntas ni controla visitantes más tardíos con el mismo D.

## Control por índice

En 2²⁰≤k<2²¹ se condiciona a los 4789 índices con ¬C(k,20,0). Un voto por k. El [cruce completo](cruce_visitante_tres_20261216.jsonl) conserva la misma población en las 25 fechas. Cada columna cuenta ausencias.

| J | H=20 | H=24 |
|---:|---:|---:|
| 0 | 4789 | 3471 |
| 1 | 4719 | 3414 |
| 2 | 4507 | 3254 |
| 3 | 3670 | 2648 |
| 24 | 1266 | 883 |

De los 883 sin contacto izquierdo, 688 pertenecen a 21 módulo 64, 161 a 303 módulo 512 y 34 a 63 módulo 64. Ninguno llega al corte propio por abajo. En k=1748309, 1853269 y 1965909 hay reunión con y y apoyo derecho. Quedan los 880 pendientes izquierdos de [A33](CRIBA_IZQUIERDA.md). El [paso a otras alturas](TRES_CLASES_IZQUIERDA.md) exige una prueba aparte.

## Reproducción

Desde esta carpeta con D en LEAN_PATH, los [objetos de la criba anterior](CRIBA_IZQUIERDA.md#reproducción) y el a20.txt de [la inducción simultánea](INDUCCION_AISLADAS.md#controles-y-reproducción) preparados, ejecutar

    lean --version
    for f in ProgresionesVisitante SelectorTres FiltroTres TablaFiltroTres ValidarFiltroTres RestosFiltroTres PeriodoFiltroTres IntervaloVisitantes ContinuarFiltroTres
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    python3 -B control_visitante_tres.py --generar "$D/restos3.txt"
    cmp "$D/restos3.txt" restos_visitante_20261216.txt
    g++ -std=c++17 -O3 -Wall -Wextra -pedantic visitante_tres.cpp -o "$D/vt"
    "$D/vt" "$D/restos3.txt"
    python3 -B control_visitante_tres.py --cruce restos_izquierda_20261216.txt "$D/a20.txt" "$D/cruce3.jsonl"
    cmp "$D/cruce3.jsonl" cruce_visitante_tres_20261216.jsonl

[Python](control_visitante_tres.py) reconstruye pendientes por diferencias. [C++](visitante_tres.cpp) recorre todos los k de 1 a 28 311 552 por preimágenes de cada sitio, incluidos los bordes. La primera fecha j del visitante es 0, 1, 2 o 3 en 28 182 312, 1821, 5643 y 22 538 casos respectivamente. Para el cruce, Python usa búsqueda inversa por niveles desde todo el prefijo y elimina sitios imposibles por tamaño o por divisibilidad por 3. [Los axiomas y las huellas](evidencia_visitante_tres.txt) distinguen la lista interna certificada de la comprobación de archivos.
