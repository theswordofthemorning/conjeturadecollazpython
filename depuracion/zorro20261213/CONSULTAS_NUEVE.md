# Ratón y Leonas · Cuánto hay que saber antes de una reunión

15 de diciembre de 2026 · [Una clase](UNA_CLASE.md) · [Banda de reuniones](BANDA_ONCE.md) · [Verificador](IndiceOnce.lean)

Usamos T en positivos, con x/2 en pares y (3x+1)/2 en impares, continuando después de 1. Escribimos u∼v cuando Tⁱ(u)=Tʲ(v) para ciertos i,j≥0 independientes. Sea g(a) la identidad de 2a−1 para ∼ y H(q) la pregunta g(q)=g(2q). En esta nota todas las consultas a H tienen q≡11 módulo 12.

**Teorema.** Para cada a>1 basta conocer las reuniones H(q) con q<9a para obtener g(a)=g(1). Si a es el primer índice cuya identidad difiere de g(1), tiene que fallar alguna H en

    a ≤ 2q,     q < 9a,     q ≡ 11 módulo 12.

La conversión al problema propuesto es exacta. Si q=12k+11, T³(2q−1)=9k+8 y T⁴(4q−1)=81k+74. Por tanto H(q) equivale a x∼9x+2 en x=9k+8. Las dos igualdades y la equivalencia se comprueban en Lean. El índice a mide impares de la forma 2a−1. El tamaño de q no mide la duración de la órbita.

## Cómo se controla el coste

Las tres aristas incondicionales de [Banda](../raton20261212/Banda.lean) permiten recorrer las igualdades g(2z)=g(3z), g(4z−1)=g(z) y g(4z+1)=g(3z+1). Al consultar H(q) se puede pasar de q a 2q o a 3q en ambos sentidos. En todos los puntos se usa el mismo parámetro v de la clase a=Av+B, v≥0. Una llamada q=uv+b satisface u≤9A y b<9B. Las posiciones intermedias sin consulta pueden exceder el límite.

| Tabla | Hojas | Aristas | Consultas | Máximo entre u/A y b/B |
|---|---:|---:|---:|---:|
| [Anterior](caminos_una_clase_20261215.txt), sólo 12 y 11 | 22 | 176 | 22 | 1152 |
| [Con coste](consultas_nueve_20261215.txt) | 206 | 2636 | 177 | 9 |

Se empieza con las doce clases módulo 12. En una hoja abierta se separan v par e impar. En cada hoja final el último índice es positivo y menor que a para a>1. Para a=1 ya tenemos la raíz. Como todas las consultas necesarias para reducir un índice menor quedan también bajo 9a, la inducción fuerte da la primera afirmación. Si 2q<a y a es el primer fallo, los dos extremos ya tienen identidad g(1), de donde se obtiene también el extremo inferior de la banda.

## Qué falta para la inducción propuesta

Si Q es la primera H falsa de la clase, todos los índices positivos con 9a≤Q están unidos a la raíz. El extremo izquierdo g(Q) se puede llevar a g((Q+1)/6) mediante g(4z−1)=g(z) y g(3z)=g(2z). El extremo derecho es g(2Q). La tabla por sí sola no alcanza esos dos índices. Un coste **estrictamente** inferior a a/2 en cada descenso bastaría, pues podríamos aplicar el argumento a todos los índices hasta 2Q sin consultar Q. La cota 9a es suficiente para una implicación parcial. No se ha probado que sea óptima.

La búsqueda también ensayó módulos iniciales 36 y 108 a coste 8, con divisiones binarias y un límite de nodos. Quedaron hojas sin camino en ese ensayo. Eso no excluye otras rutas ni otra organización de la inducción.

## Evidencia

Con DescensoRamas de Ratón y [UnaClase](UnaClase.lean) en LEAN_PATH, compilar [IndiceOnce](IndiceOnce.lean) y generar la tabla en el directorio temporal incluido en LEAN_PATH.

    python3 -B consultas_nueve.py --ruta . --destino "$directorio/TablaNueve.lean" --buscar
    (cd "$directorio" && lean -o TablaNueve.olean TablaNueve.lean)

[Recuento](evidencia_consultas.txt) del [generador](consultas_nueve.py). Lean 4.32.2 verifica cada arista, el coste, las particiones y los teoremas raiz, banda, trasladar y nueve. Los listados de axiomas usan a lo sumo propext, Classical.choice y Quot.sound.
