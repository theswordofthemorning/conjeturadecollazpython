# Ratón, Leonas, Cigarras y Vicuñas · El mínimo detrás de una hoja

17 de diciembre de 2026 · C254, B245 y A244 · [Decisión anterior](RELOJ_RELEVO.md#balance-y-decisión) · [Antecedente](ENTRADAS_BASE.md)

## Preguntas antes de abrir las tablas

**C254.** ¿Qué enlace a un elegido menor se puede justificar a partir de una hoja de código grande? Separar tres condiciones sobre la misma hoja. Sirve su código distinguido, la huella antigua de algún elegido menor o cualquier camino en su componente antigua. Sólo el último criterio permite transitar por otros lados en el destino. Para inducción basta tener un enlace por cada elegido positivo, con base 0.

**B245.** Para w mínimo elegido derecho en [L,2L), L=2^(h+1), H=⌊6h/5⌋, conservar w y todos sus lados iniciales al mover el plazo de H+4 a H+5. Los testigos del destino se congelan en H. Contrastar la incorporación de una hoja del destino con una entrada en sentido contrario. Reconstruir las incidencias sin deducirlas de que el mínimo final haya bajado.

**A244.** Un voto por mínimo y altura en h=13…21. Cruzar el éxito por código con el éxito por la componente del destino. Dentro de los 1780 descensos de h=13…18 que faltaban en la [revisión](REVISION_RUTA.md), medir qué parte se explica y qué papel tienen los intermediarios. Contrastar en h=19…21. Si bastan visitantes elegidos individuales, buscar una condición aritmética para encontrarlos. Si hace falta una cadena, conservar el primer contraejemplo.

## C254 · Tres formas de justificar el destino

T divide el par positivo por dos y lleva al impar a (3x+1)/2, incluso tras 1. Fecha cero en cada origen. Para 0≤k<L, los códigos 2k y 2k+1 tienen orígenes 9k+2 y 81k+20. La lista de un lado contiene los terminales de las bajadas P,D,R,V desde todas sus fechas. Tomamos [la lista orientada](LISTA_TERMINALES.md). Los [códigos elegidos](INDUCCION_IMPARES.md) incluyen la base 0.

Fijar la red antigua de plazo H, un mínimo positivo w y una hoja t que lee en la ampliación algún lado de la componente inicial de w. Usar +∞ cuando falte el testigo.

1. C(t) es el código distinguido del terminal.
2. P(t) es el menor código elegido de un lado que ya leía t a plazo H.
3. M(t) es el mínimo elegido de la componente antigua de t.

Para el umbral w valen C(t)<w ⇒ P(t)<w ⇒ M(t)<w. En la primera implicación el código queda admitido porque w<2L y su origen contiene t desde la fecha cero. La segunda usa que un lector ya pertenece a la componente. Para un terminal ausente de la red antigua son infinitos P y M. Un código bruto inferior sin elegir no basta como extremo.

Las tres preguntas son predicados fijos sobre hojas ajenas a la componente de w. Por [el reloj del compañero](RELOJ_RELEVO.md#b244--cuándo-sirve-el-compañero), para cada una por separado se puede minimizar I, J o K y elegir un lado para todos los plazos. Cada vez que se amplía el conjunto de hojas aceptables, el reloj puede pasar de K a J o I, y de J a I. Si ya se acepta una hoja de W se sigue comparando I. No se vuelve al reloj de una etapa posterior. Que se conserve el reloj no obliga a conservar la demora desde Z.

## B245 · Intermediarios dentro del destino

Para cada t definir δ(t) como el número mínimo de lados antiguos intermedios hasta un lector elegido de código menor que w. Se parte de la hoja t. El lado que la acaba de traer y el último lector elegido no se cobran. No se permiten fechas posteriores a H en este recuento interior. δ(t)=0 equivale a P(t)<w. δ(t) finito equivale a M(t)<w.

Sea R(a,b) la presencia de a antes que b en la lista de un mismo lado antiguo, permitiendo igualdad. Un salto cuesta un lado. Si R(a,b) y R(a,c), entonces R(b,c) o R(c,b). En efecto, desde la aparición de a los dos sufijos siguen el mismo sucesor. En el sufijo más largo están ambas posiciones. Esto vale incluso si hubiera repeticiones.

De aquí se obtiene la prueba para cualquier presupuesto j.

    δ(t) ≤ j  ⇔  existen b,z,i,l con P(b)<w, i+l≤j,
                 un recorrido de i saltos R desde t a z
                 y uno de l saltos R desde b a z.

Un retroceso seguido de un avance se acorta a un salto por la comparabilidad recién probada. En todo camino mínimo los avances preceden a los retrocesos. Para volver desde los dos recorridos se invierte el segundo. [GiroDestino](GiroDestino.lean) verifica el acortamiento y la equivalencia para cualquier relación con esa comparabilidad. [Axiomas](evidencia_lean_minimo_destino.txt). La aplicación a las listas es escrita. Se usa el mismo principio de [orientación](ORIENTACION_ALTURA.md#cuándo-se-puede-sumar-el-coste-de-los-dos-brazos) con un visitante final gratuito y un umbral de destino.

Los predicados δ(t)≤j están anidados. Se les aplica el orden de relojes de C254. Un plazo puede dar varias hojas de destino. El coste del voto es el menor δ entre ellas.

### Los tres casos sin óptimo sólo hacia delante

Hay tres mínimos derechos de la franja para los que a H+5 es preciso retroceder en todo camino interior mínimo. En 80 715 (h=15) y 2 694 063 (h=20) basta un retroceso. Para 1 549 863 (h=19), el lado 551 685 aporta en H+5 la hoja 18 138 907. El lado 895 749 permite avanzar hasta 17 452 699. Por el lado 503 859 se vuelve a 2 550 783, en la huella del elegido 1 118 423. La enumeración descarta cero y un intermediario y las dos direcciones puras con dos. El mínimo puede usar otra conexión en la red completa.

## A244 · Comparación sobre el mismo corte

[Medición](evidencia_minimo_destino.txt) · [Cruces](cruce_minimo_destino_20261217.jsonl) · [Por mínimo](minimos_destino_20261217.txt.xz) · [Caminos](caminos_destino_20261217.txt.xz)

Se reanalizan datos del 16 de diciembre. Los 135 111 votos incluyen todos los mínimos derechos de las franjas. Se da el mismo peso a cada voto, sin hipótesis de independencia. Para C, P y M sólo se prolongan lados de la propia componente, sin cambiar el destino antiguo. En «red» se prolongan todos.

| Regla | H+4 | H+5 |
|---|---:|---:|
| Código C inferior | 24 501 | 29 459 |
| Visitante P inferior | 26 133 | 31 410 |
| Mínimo M inferior | 33 372 | 39 984 |
| Ganancia de M sobre C | 8871 | 10 525 |
| Red completa | 33 776 | 40 478 |

La tabla A/B/C/D toma las filas de código y mínimo. El cambio de ganancia es 1654/135111. Entran 1814 votos y dejan de ser adicionales 160 cuando la hoja de código menor llega a tiempo. El primer contraste aparece en h=13 para w=16 431. El lado 27 727 lee la hoja 53 355 en H+2. El lado antiguo 7905 la conecta con 45 019, ya presente en el elegido 15 006. Hace falta ese coste de un intermediario. La cifra 39 984 mide aquí el contacto con cualquier componente menor para mínimos derechos. En [Entradas a la base](ENTRADAS_BASE.md), 39 986 cuenta contactos con la componente de 1 incluyendo también mínimos izquierdos.

Para el tablero, F es salida a una componente con menor y C es entrada en la de w desde una con menor. I cuenta la intersección. Numeradores sobre N=135 111 salvo la última columna.

| Plazo | F | C | I | C−I | Hueco | I−FC |
|---|---:|---:|---:|---:|---:|---:|
| H+4 | 33 372 | 398 | 107 | 291 | 101 448 | 391607/6084994107 |
| H+5 | 39 984 | 494 | 160 | 334 | 94 793 | 207296/2028331369 |

El hueco incluye a quienes no descienden. Entre los que sí lo hacen, a H+5 quedan 160 sin ninguno de estos dos contactos. Son distintos de los 160 de la intersección. Tampoco basta prolongar un solo tercero para esos votos. Un lado puede lograrlo por sí solo únicamente si pertenece a uno de los dos extremos o si toca a ambos. Se comprueban los tres casos.

### Los 1780 y el contraste posterior

Se excluyen de los descensos de la red los ya cubiertos por C(t)<w o por la [visita derecha a 72p+17](REVISION_RUTA.md#comparación-para-elegir-ruta). La prioridad de las filas evita duplicaciones. «Entrada» sólo cuenta los aún no explicados por el destino propio.

| Mecanismo a H+5 | h=13…18 | h=19…21 |
|---|---:|---:|
| Visitante elegido antiguo, δ=0 | 318 | 1632 |
| Un intermediario | 1317 | 6915 |
| Dos | 62 | 242 |
| Tres | 5 | 15 |
| Cuatro | 1 | 0 |
| Entrada desde una componente menor | 43 | 185 |
| Sólo un tercero, sin los anteriores | 0 | 0 |
| Requieren combinar prolongaciones | 34 | 126 |
| Total | 1780 | 9115 |

En el conjunto sin aquella exclusión se cuentan 8574 votos a H+5 con M suficiente y P insuficiente. Por número de intermediarios, 8248, 305, 20 y 1 requieren de uno a cuatro. Es un máximo observado. El caso de cuatro, 27 759, da la [familia de plazos fijos](CUATRO_INTERMEDIOS.md).

## Control y alcance

[Incidencias](incidencias_destino.py) reconstruye las hojas antiguas de los lados ajenos a la base por el reloj de pares y obtiene las nuevas por bajadas. Se identifican las antiguas no base por inventario. En el [cociente histórico](CONTROL_TRANSICION.md) todo terminal nuevo aparece en una flecha nueva porque llega conectado a algún lado antiguo. Los extremos que no son sumideros antiguos son precisamente los nuevos. Las hojas restantes pertenecen a la base. Sus propios lados [no pueden salir](ORDEN_HUELLAS.md). El lector [por visitas ordinarias](visitantes_destino.cpp) contrasta la existencia de un lado antiguo para cada terminal consultado y el sumidero de su menor lado bruto. Usa la [ventana exacta](PREFIJO_EXACTO.md). Para 1 sirve el elegido 0.

[El control de los mínimos](control_minimo_destino.py) recompone por unión de incidencias la red en H+4 y H+5. La última coincide por componente con las raíces archivadas y se recuperan también los totales de los dos lados del calendario. El [barrido por capas](profundidad_destino.py) toma sólo las hojas que pueden llevar al destino pedido. Para cada frontera obtiene todos los lados incidentes por visitas físicas, reconstruye sus listas por el reloj de pares y verifica las incidencias de los testigos por bajadas. El [resumen](resumen_destino.py) compara por mínimo los resultados y las orientaciones. La necesidad de cada distancia positiva es un cálculo finito externo.

En el archivo de mínimos, una fila por h,w y ampliación d, «final» es el mínimo de la red completa. «uno», «dos» y «tres» restringen P a las primeras dos, tres y cuatro visitas de la ventana a 20 módulo 27, incluyendo en cada caso el 1 por la base. «ordinaria» limita esas visitas a H+2. «solo» pide M directamente desde w. «visita» usa la marca 72p+17 y «tercero» registra el contacto simultáneo por un lado ajeno a ambos extremos. «cadena» exige que ningún lado por sí solo sea suficiente.

El archivo de caminos guarda h,w,d,v,j,m y luego t₀,v₀,…,tⱼ,vⱼ. Para cada w y cada t₀ con M(t₀)<w alcanzado, d es la primera fecha relativa y v un emisor. El coste mínimo es j. La máscara m suma los bits 1 para directo, 2 para avances, 4 para retrocesos y 8 para ambos sentidos en un mismo camino. Se conserva un camino mínimo y todos los tipos óptimos. Las alturas 19 a 21 contrastan los resultados de las seis anteriores con datos históricos. No se prueba una cota absoluta.

## Reproducción

Desde esta carpeta con Python 3, C++20 y Lean 4.32.2. Usar el [paquete guardado](RELEVO_PORTATIL.md#datos-individuales-sin-repetir-los-censos).

```sh
set -eu
R=$(mktemp -d)
mkdir "$R/datos"
tar -xJf minimos_20261216.tar.xz -C "$R/datos"
g++ -std=c++20 -O3 -Wall -Wextra visitantes_destino.cpp -o "$R/visitar"
set -- 13 14 15 16 17 18 19 20 21
python3 -B incidencias_destino.py --datos "$R/datos" --salida "$R" --alturas "$@"
for h in "$@"
do
    "$R/visitar" "$h" "$R/consultas$h" > "$R/visita$h"
done
python3 -B control_minimo_destino.py --datos "$R/datos" --salida "$R" --alturas "$@"
python3 -B profundidad_destino.py --datos "$R/datos" --salida "$R" --ejecutable "$R/visitar" --alturas "$@"
python3 -B resumen_destino.py --salida "$R"
cmp "$R/cruce_minimo_destino_20261217.jsonl" cruce_minimo_destino_20261217.jsonl
for f in minimos caminos
do
    xz -dc "${f}_destino_20261217.txt.xz" | cmp - "$R/$f.txt"
done
lean -j2 GiroDestino.lean
```
