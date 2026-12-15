# Gatas y Ratón · Qué conserva la terna terminal

15 de diciembre de 2026 · [Protocolo B01](TANDAS.md#b01--siguiente-contraste) · [Continuaciones](CONTINUACIONES.md) · [Registro de la fase](RECORRIDO.md)

**En el tramo de 39753 longitudes bastan tres sitios por palabra en g=2372**, sin margen y sin heredar coberturas. El resultado anterior permitía cuatro. Con hasta dos sitios quedan 337 longitudes pendientes en el ensayo principal. Para g=2371 hay una obstrucción de tamaño incluso suponiendo una separación perfecta en esas mismas ventanas. Sigue abierta la transferencia a fecha libre.

## El mismo origen

Tomamos T sobre los positivos, con un paso x/2 en pares y (3x+1)/2 en impares, sin detener en 1. Para n fijo escribimos xⱼ=Tʲn, yⱼ=Tʲ(n+1), pⱼ y qⱼ para sus cuentas de entradas impares en [0,j). Hasta H inclusive se exige xⱼ≥n, 2 max(xⱼ,yⱼ)≤17n y al final x_H=y_H con p_H=q_H. Sea i la primera fecha en que llega a xᵢ una trayectoria de un positivo menor en a≤min(1,i) pasos. Se supone que existe i y que falta el [certificado F(1,i)](RETORNO_ESTRECHO.md#pregunta-en-un-origen-fijo). Ponemos r=n mod 2ⁱ y L mínimo natural con r≤1024·2ᴸ.

En un comienzo interior j se conserva la altura inicial b, la terna (z,c,t) y las l paridades izquierdas. Aquí z=1+pⱼ−qⱼ, t=xⱼ mod 81 y c=yⱼ−3xⱼ para z=0 o c=3^(z−1)yⱼ−xⱼ en otro caso. El [paso de la terna](UnaLongitud.lean) depende sólo de ella y de la paridad izquierda a. La derecha es (a+c) mod 2 y el resto siguiente es 41(3ᵃt+a) mod 81. Hasta i las paridades de r y n coinciden. Dos apariciones del mismo código tienen por inducción la misma terna terminal. Tienen también la misma altura terminal e porque es b más el peso de la palabra menos E(l), el incremento del exponente inferior del diagrama.

En [Terminal.lean](Terminal.lean), `mismaTerna` usa una marca en u≥i. La [marca obligada](UnaVisita.lean) da una visita de un paso, por lo que la primera visita ocurre a más tardar en esa marca. No se presupone que ambas fechas coincidan.

## Separación por grupos

Mantenemos las [condiciones exteriores y la rotación](CONTINUACIONES.md#contar-las-continuaciones). El paso l es el final del código y el comienzo de la continuación. Para cada ventana se conservan 64 pasos de pasado y P+64 de futuro. El horizonte P toma el valor B de la ventana original. El filtro ancho permite que cambie la fase. La terna que agrupamos es la del paso l, **antes** de leer las P paridades. No se exige una misma terna al final de sus distintas continuaciones.

Para una etiqueta conservar los restos distintos de TˡX módulo 2ᴾ con X=Tʲr compatibles con alguna continuación admitida en el diagrama de 190 ternas. Usamos tres etiquetas sucesivas, e, luego (e,t) y finalmente (e,z,c,t), todas en el paso l. La unión al olvidar un dato recupera el conjunto anterior. Para cada grupo multiplicar por la inversa de 3^(E(l)+e+3) módulo 2ᴾ. Ordenar en círculo. Tomar la menor distancia entre un elemento y el que está m posiciones más adelante, o 2ᴾ si hay a lo sumo m elementos. G(m) es el mínimo entre grupos de la misma partición.

Refinar un grupo no puede disminuir la distancia mínima. Por la [diferencia de sitios](CONTINUACIONES.md#diferencias-posibles), los restos rotados de un mismo código están dentro de 2ᵈ posiciones consecutivas, d=L−8−l≥0. Si 2ᵈ≤G(m), caben a lo sumo m sitios distintos, pues m+1 ocuparían una distancia de al menos G(m) y a lo sumo 2ᵈ−1. La igualdad sirve. El máximo de sitios sigue siendo **por código**. Añadir el dato terminal no multiplica el número de códigos.

## Población y contraste

Se usan las 6652 ventanas y los enteros zₗ del [lote del 14](testigos_continuaciones_20261214.jsonl). Cada L de 276214 a 315966 tiene un voto. Se necesita una ventana y un m que cumplan simultáneamente la separación y una de las [dos cotas de tamaño](CONTINUACIONES.md#del-número-de-sitios-al-exponente). Con S=⌊23715l/100000⌋ y K=25781(m zₗ 2^(S−32)+2)+l+22 se pide K≤2^65536 o K^2500≤2^(593L). El control conserva el mayorante redondeado de la ficha anterior.

La primera pasada sólo usa la altura. Con hasta dos sitios deja 908 longitudes. Para cada una se elige la mayor l con 0≤d≤P que pasa el tamaño para m=2, sin exigir todavía la separación. Son 657 ventanas distintas. Se añade la misma elección para cada m de 1 a 3 en las tres longitudes pendientes con tres sitios y la ventana l=276266 del borde de separación. Resultan 661 ventanas. En las demás se mantiene la altura. La selección depende del primer resultado y mide el rescate de esos casos. No es una muestra aleatoria.

| Información en las 661 ventanas | Pendientes con un sitio | Con hasta dos | Con hasta tres |
|---|---:|---:|---:|
| Altura | 15331 | 908 | 3 |
| Altura y resto | 14981 | 476 | 1 |
| Altura y terna | 14733 | 337 | 0 |

Las siguientes tres filas dan certificados concretos para los huecos que dejaba la altura con hasta tres sitios. En cada fila se aplica el segundo control de tamaño.

| L | l | P | m | 2ᵈ | G por altura | G con resto | G con terna |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 279062 | 279038 | 52 | 1 | 65536 | 18387 | 99744 | 99744 |
| 286196 | 286172 | 40 | 3 | 65536 | 57092 | 57092 | 1954016 |
| 295446 | 295430 | 40 | 1 | 256 | 85 | 1480 | 1480 |

**Segundo ensayo.** En L=286196 se retrocede una ventana hasta l=286166. El horizonte propio cambia a P=46 y d a 22. Con m=3 se obtiene 3653888 < 4194304 ≤ 29068280, comparando altura, umbral y resto. También pasa el tamaño. Por tanto el resto solo, junto con la altura, basta para completar el tramo si se añade esta ventana. La terna aporta una segunda solución en otro corte. Se guardó el [ensayo posterior](segunda_ventana_20261215.jsonl) fuera de la comparación inicial.

## A/B/C/D en las 908 longitudes

En las dos series el índice es 2372 y el campo plazo vale 0, 1 o 2 según se conserve altura, resto o terna. Cada fila compara 0 con el plazo indicado. Para la primera serie se compara la ventana fija con m=2 frente a la elección libre con hasta dos. En la segunda se compara la elección libre con hasta dos frente a hasta tres. No se incluyen los votos del segundo ensayo.

| Serie | Plazo | A | B | C | D | Quedan al final |
|---|---:|---:|---:|---:|---:|---:|
| abc_terminal_dos | 1 | 0 | 421 | 0 | 432 | 476 |
| abc_terminal_dos | 2 | 0 | 556 | 0 | 571 | 337 |
| abc_terminal_sitios | 1 | 0 | 432 | 905 | 907 | 1 |
| abc_terminal_sitios | 2 | 0 | 571 | 905 | 908 | 0 |

## Qué bloquea la escala 2371

El tamaño del catálogo es decisivo. Incluso si G(1)=2ᴾ, tenemos d≤P≤52. En las 6652 ventanas el menor zₗ es 8352803663, superior a 2³². Así para m≥1 se cumple K>2^(S+14). Para todo l≥276206 y 0≤d≤52,

    10000(S+14) − 2371(l+8+d) ≥ 125843.

En efecto 10000S≥2371,5l−10000. Basta poner l=276206 y d=52 en la cota inferior resultante. De aquí K^10000>2^(2371L+400), incluso dando a la comparación 400 unidades de margen en esa escala. En los datos, al usar S−32+⌊log₂(25781 zₗ)⌋ en lugar de S+14, el déficit mínimo en d=P es 151054 unidades, más de quince bits. Para la rama K≤2^65536, la mayor L siquiera posible con m=1 y d=P es 276336. Es una condición necesaria, sin verificar la separación a ese extremo.

Esta imposibilidad corresponde a **estas cotas de K y a estas ventanas**. No es una cota inferior sobre el verdadero número de palabras. Mejorar sólo la separación con ese horizonte deja fuera todo L>276336 en g=2371. Conviene cambiar el recuento o la deducción de tamaño antes de extender el censo.

## Alcance para la copa

El supuesto fallo ya incluye una visita. Afinar el certificado de la transferencia conserva esa hipótesis. No se obtiene una familia nueva de orígenes con visita ni se excluye la aproximación de exponente 1907/593. Quedan abiertos los ciclos y la divergencia. Una longitud pendiente cuenta una insuficiencia de este control.

## Verificación

El [control](control_terminal.py) avanza por las ternas y reúne los conjuntos desde la partición más fina. El [contraste](verificar_terminal.py) reconstruye predecesores a partir de pares de enteros, rota con dos productos parciales y forma cada partición por separado. Comprueba todas las huellas, extremos y testigos. Una [fila](testigos_terminal_20261215.jsonl) guarda l, zₗ, E(l), P, las L de ventana fija, SHA-256 de los conjuntos por estado y los tres resultados. Cada resultado conserva número de grupos, suma y máximo de tamaños, G(1) a G(3) y, para cada mínimo, grupo y primer resto rotado. Los candidatos comunes entre grupos se cuentan una vez dentro de cada grupo.

El [balance](balance_terminal.py) recorre los d que permite la separación. Su [verificación](verificar_balance_terminal.py) busca primero por bisección el mínimo L que cumple el tamaño con otra tabla de raíces y reconstruye los [5448 votos](clases_terminal_20261215.jsonl). Véase el [resumen](evidencia_terminal.txt). Ambos usan las cotas zₗ previamente contrastadas en [fase constante](FASE_CONSTANTE.md#escala-y-error).

Desde este directorio con Python 3 y NumPy 2.5.5, y la base regenerada para la última línea.

```sh
salida=$(mktemp -d)
python3 -B control_terminal.py --procesos 5 --salida "$salida"
python3 -B control_terminal.py --procesos 1 --salida "$salida" --segunda
python3 -B balance_terminal.py --directorio "$salida" > "$salida/evidencia_terminal.txt"
for f in evidencia_terminal.txt *_terminal_20261215.jsonl segunda_ventana_20261215.jsonl; do cmp "$f" "$salida/$f"; done
python3 -B verificar_terminal.py --procesos 5 --testigos "$salida/testigos_terminal_20261215.jsonl"
python3 -B verificar_terminal.py --procesos 1 --testigos "$salida/segunda_ventana_20261215.jsonl"
python3 -B verificar_balance_terminal.py --directorio "$salida" --base ../../afirmaciones.db
```

Lean 4.32.2 con UnaLongitud compilado. Los cinco `#print axioms` de Terminal usan sólo propext, Quot.sound y, en dos de ellos, Classical.choice. Se formalizaron la coincidencia terminal bajo las hipótesis indicadas, la contradicción por separación y la obstrucción de tamaño bajo cotas sobre l, d y zₗ. Quedan fuera de Lean la enumeración, la construcción de la lista circular y el paso desde los cálculos a la aplicación global.
