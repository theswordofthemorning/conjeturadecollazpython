# Dos candidatas a la OEIS para encuentros con menores

15 de diciembre de 2026. Preparadas para revisión, sin envío ni número asignado.
Véanse los [dos relojes de Gatas y Ratón](../zorro20261213/PRIMERAS_VISITAS.md)
y los [plazos óptimos](../zorro20261213/PLAZOS_FUSION.md).
La definición de visita procede de la sección 1.1 del
[preprint del 15-12](https://doi.org/10.5281/zenodo.25220569). Las series
suprimen el presupuesto fijo J y conservan j≤i.

Sean T la función [A014682](https://oeis.org/A014682), T(x)=x/2 si x es par
y T(x)=(3x+1)/2 si es impar, y T⁰ la identidad. Se continúa después de 1.
Para n≥2 se busca el primer i≥1 con

    Tⁱ(n) = Tʲ(u),     1 ≤ u < n,     0 ≤ j ≤ i.

El reloj entrante puede usar menos pasos. En estas dos series **no hay tope
fijo J**, restricción de altura ni hipótesis sobre n+1.

## Primera fecha

[Tabla para 2 ≤ n ≤ 100000](b_primer_encuentro.txt). Usar −1 si la fecha no existe.
La existencia para todo n≥2 equivale a Collatz. Si todo n alcanza 1 basta
tomar u=1 y j=0. En sentido inverso, por inducción fuerte u alcanza 1 y
su órbita vuelve a 1 después de cualquier fecha dada, de modo que n también
llega. El valor −1 es una convención matemática. Un plazo de cálculo agotado
no justifica registrarlo.

- **Name** Least i >= 1 such that T^i(n) = T^j(m) for some 1 <= m < n and 0 <= j <= i, where T is the Collatz map A014682, or -1 if no such i exists.
- **Offset** 2,2
- **Data** 1,4,1,2,1,7,1,2,1,5,1,2,1,6,1,2,1,4,1,2,1,5,1,2,1,59,1,2,1,56,1,2,1,4,1,2,1,8,1,2
- **Example** T^6(15) = 20 = T(13). No earlier point qualifies. The first strict drop occurs at step 7.
- **Crossrefs** A014682, A126241.

## Orígenes que tienen una visita antes del descenso

[Tabla de los primeros 6240 términos](b_antes_del_descenso.txt), todos los casos
hasta 100000. La primera fecha debe existir y todos los valores de T⁰(n)
a Tⁱ(n) deben ser al menos n. La definición incluye la posibilidad de que
n nunca descienda. Si Tⁱ(n)<n, el propio sitio sirve con j=0, por lo que
la primera fecha nunca es posterior a un descenso existente.

- **Name** Numbers n >= 2 such that T^i(n) = T^j(m) for some 1 <= m < n and 0 <= j <= i with T^k(n) >= n for 0 <= k <= i, where T is the Collatz map A014682.
- **Offset** 1,1
- **Data** 15,63,79,91,95,103,111,143,155,167,207,223,231,251,255,271,283,287,319,335,351,359,367,383,399,411,415,447,463,479,487,511
- **Example** 15, 23, 35, 53, 80, 40, 20 stays above or at 15 and meets the trajectory from 13 at 20.
- **Crossrefs** A014682, A126241.

Infinitud. El ejemplo de 15 de [Angeltveit, §2.3](https://arxiv.org/pdf/2602.10466#page=6)
da una progresión completa. Para n=64t+15 y t≥0, los seis valores siguientes son
96t+23, 144t+35, 216t+53, 324t+80, 162t+40 y 81t+20=T(54t+13).
Todos superan n y 54t+13<n.

## Cotejo

El 15-12 se cotejaron los prefijos de 32 y 12 términos, respectivamente,
con las 402768 entradas de [stripped.gz](https://oeis.org/stripped.gz) del 14-12
a las 05:49 UTC. No aparecieron esos bloques consecutivos. El tiempo de
descenso [A126241](https://oeis.org/A126241) ya difiere en n=15. Una búsqueda por
términos no demuestra novedad. Comprobar de nuevo antes de proponerlas.
La huella SHA-256 de la instantánea fue
`00f108d0886f7cc24a58e13b780341ea89cf1dd6dc1a51620688e1755c7cb9b7`.

Dos algoritmos de [calcular.py](calcular.py) dan los mismos valores. El primero
guarda por sitio el origen mínimo alcanzado hasta la fecha i, incluidos los
menores en la ronda actual. El segundo avanza por origen y guarda la menor
fecha de llegada de todos los orígenes anteriores. Basta el máximo obtenido
por la primera implementación porque en cada encuentro se pide j≤i.
El máximo finito en este rango fue 135, alcanzado por primera vez en 35655.

```sh
destino=$(mktemp -d)
python3 -B calcular.py --limite 100000 --plazo 500 --salida "$destino"
cmp b_primer_encuentro.txt "$destino/b_primer_encuentro.txt"
cmp b_antes_del_descenso.txt "$destino/b_antes_del_descenso.txt"
```
