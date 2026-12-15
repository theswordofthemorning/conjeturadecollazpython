# Ratón y Leonas · Qué bastaría demostrar en una sola de las veinte filas

15 de diciembre de 2026 · [Los treinta prefijos](TREINTA_CALENDARIOS.md) · [Criterio de cierre](CIERRE_FECHAS.md) · [Cuatro certificados](caminos_una_clase_20261215.txt) · [Control](evidencia_cierre.txt)

Escribimos u∼v cuando Tⁱ(u)=Tʲ(v) para algunos i,j≥0 independientes. T divide por dos al par y lleva al impar a (3n+1)/2. Consideramos los positivos y seguimos tras 1. En **cualquiera de las cuatro filas** de esta tabla, demostrar 2q−1∼4q−1 para todo q de la clase elegida equivale a Collatz.

| Clase de q | Hojas de descenso | Módulo final | Aristas | Máximo por hoja | Filas parciales desde cero |
|---|---:|---:|---:|---:|---|
| 7 módulo 12 | 22 | 96 | 393 | 78 | 2, 4 |
| 11 módulo 12 | 22 | 192 | 176 | 31 | 20 |
| 3 módulo 36 | 159 | 18432 | 3245 | 100 | 21, 24 |
| 15 módulo 36 | 147 | 18432 | 3432 | 131 | 3, 5, 6, 7, 9 a 19 |

Lo que se ha certificado es la suficiencia de cada hipótesis por separado y su necesidad. Las cuatro reuniones universales están abiertas.

## Por qué basta una clase

Sea g(a) la identidad de 2a−1 para ∼. Las [reglas de Ratón](../raton20261212/Banda.lean) permiten recorrer en ambos sentidos g(2a)=g(3a), g(4a−1)=g(a), g(4a+1)=g(3a+1). La hipótesis añade g(q)=g(2q) sólo en la clase elegida. Cada hoja da un recorrido válido para todos los índices av+b de la hoja, v≥0. Se exige que el destino positivo sea menor para av+b>1. Se cubren todos los restos al partir por paridad. Así g(a)=g(1) por inducción fuerte, y los pares se reducen al dividir por dos. En la otra dirección todos se reúnen en 1.

El archivo de caminos da m,r,a,b y una palabra. Las cifras 0 a 9 aplican respectivamente 4z−1, (z+1)/4, (3z+1)/4, (4z−1)/3, 2z/3, 3z/2, 2z, 3z, z/2, z/3. Las cuatro últimas requieren que el índice menor sea r módulo m. Se comprueban pendientes y términos independientes.

## Cómo entra un solo origen

Fijar **una** de las veinte filas parciales de la [tabla de treinta](treinta_calendarios_20261215.jsonl), con representante b y corte h. Sean n=b+9·2ʰt, w el peso de b en h entradas y C=(Tʰ(b)+1)/9. El traslado da

    (Tʰ(n)+1)/9 = C + 3ʷt.

Considerar sólo los índices que cumplen C+3ʷt=4ʲq con j≥1 y q≡3 módulo 4. Son clases disjuntas con un resto de t módulo 4^(j+1) por j. Suman 1/12 de la fila. El índice t fija j y q. Los dos visitantes 2q−1 y 4q−1 son menores que n, pues 4q≤4ʲq y en las veinte filas C<b y 3ʷ≤9·2ʰ.

**Collatz equivale a que cada uno de esos n se reúna tanto con 2q−1 como con 4q−1.** También basta que para cada q de la clase se encuentre un solo n de la forma indicada que se reúna con los dos. El hecho de que un origen cualquiera se reúna con algún menor no implica por sí solo que se reúna con ambos.

En efecto, sea d=1 si 3 no divide C y d=3 en el otro caso. En la tabla d es la mayor potencia de tres que divide C. La clase de q en la primera columna es exactamente q≡C módulo 3d junto con q≡3 módulo 4. Para cada q de esa clase existe j en cualquier intervalo de 3ʷ/(3d) exponentes positivos consecutivos que da el índice buscado. Aplicar [GiroCuatro.alcanza](GiroCuatro.lean) a q/d y C/d módulo 3ʷ/d. Son unidades del mismo resto módulo tres y 0<C<3ʷ. El lema se demuestra levantando una cifra ternaria por vez mediante 4^(3ᵏ)=1+3^(k+1)(3z+1). Así t es natural y cada q está representado. Si los dos visitantes comparten futuro con ese n, también lo comparten entre sí. Se aplica la primera tabla.

## Qué falta en la copa

Poner x=(3q−1)/4 y R(x)=9x+2. Las identidades exactas son

    T³(2q−1)=x,    T⁴(4q−1)=R(x),    T^(h+2j+2)(n)=R^(j+1)(x).

En el origen, los 2j impares llevan a 9^(j+1)q−1, que es 2 módulo 4. Sigue la salida par e impar. En esa fecha aún no existe F por [el calendario](TREINTA_CALENDARIOS.md). Queda abierta la reunión de esos sitios con relojes libres. Ésta es una pregunta de conexión con la raíz que nace al estudiar las fechas. Es distinta de hallar el instante de la primera F.

## Comprobaciones

Usar DescensoRamas de [Ratón](../raton20261212/FAMILIA_ONCE.md#reproducción) en LEAN_PATH e incluir el directorio temporal. Ejecutar

    lean -o "$directorio/UnaClase.olean" UnaClase.lean
    lean -o "$directorio/GiroCuatro.olean" GiroCuatro.lean
    python3 -B caminos_una_clase.py --archivo caminos_una_clase_20261215.txt --destino "$directorio/CuatroClases.lean"
    (cd "$directorio" && lean -o CuatroClases.olean CuatroClases.lean)

El [generador](caminos_una_clase.py) admite --buscar para reconstruir los caminos en un archivo nuevo. En Lean 4.32.2 los criterios de las cuatro clases usan a lo sumo propext, Classical.choice y Quot.sound. [UnaClase](UnaClase.lean) usa el verificador de [DescensoRamas](../raton20261212/DescensoRamas.lean). El enlace al mapa clásico está en [CierreFechas](CierreFechas.lean). Las cuatro equivalencias y el levantamiento ternario están formalizados. La aplicación a las veinte filas, la densidad y las tres identidades finales son prueba escrita. El [contraste](verificar_cierre.py) verifica los parámetros de todas las filas y evalúa ejemplos de las identidades.
