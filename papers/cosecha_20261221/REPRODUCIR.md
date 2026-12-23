# Cómo comprobar las fechas del borrador

> Estas pruebas se conservan con el borrador inicial. Para la [versión publicada](https://doi.org/10.5281/zenodo.25499827) usar las [instrucciones del suplemento](plazos/supplement/README.md), que incluyen la compilación y la reproducción en Lean.

En la carpeta de [este borrador](reloj.pdf), usar Python 3.10 o posterior. Basta la biblioteca estándar. Los scripts no escriben archivos, no requieren conexión y no dependen del resto del laboratorio. Para regenerar el PDF desde [la fuente](reloj.tex), ejecutar `tectonic -X compile reloj.tex`. El repositorio ignora los PDF por defecto.

```bash
python3 -B ejemplos.py
python3 -B cobertura.py
python3 -B frontera.py
```

## Qué se verifica

1. [Ejemplos](ejemplos.py) calcula los plazos mínimos de cada perfil con la recurrencia de la sección 4. Los contrasta enumerando posiciones y, en las dos fechas de la frontera global, invirtiendo literalmente el mapa para cada destino positivo menor que $3^{K+w}$ coprimo con 3. El lema 3 explica por qué esos representantes bastan.

```text
M=2 w=2 umbrales D=[6, 6] d=7
M=2 w=3 umbrales D=[9, 8] d=10
M=12 w=3 umbrales D=[10, 15, 54] d=56
M=12 w=4 umbrales D=[13, 17, 30] d=32
```

2. [Cobertura](cobertura.py) lee los pares de [17 tritos](arcos17.csv) y [18 tritos](arcos18.csv). Cada fila proporciona dos posiciones $0\le i<j<D$ en el sufijo, numeradas desde cero. A partir del exponente inicial $a=0$ se exige $3\cdot 2^i+2^j\equiv 2^a\bmod 3^{k+2}$. Desplazar las dos posiciones cubre $D-j$ exponentes consecutivos. El siguiente par arranca en $a+D-j$. El intervalo final incluye un período completo de las potencias de dos. El número de pares cuenta tramos del certificado, no trayectorias.

```text
k=17 D=238897 pares=3797 [0,774941079) periodo=774840978
k=18 D=238961 pares=13033 [0,2324582785) periodo=2324522934
```

El corte de 238897 es suficiente para reducir a 17 tritos. No se afirma su minimalidad. Los 64 pasos de margen sirven para recuperar hasta 16 impares a razón de cuatro pasos por impar. En la segunda fila se suman los 16 pasos iniciales para obtener 238977.

3. [Frontera](frontera.py) parte de los restos y destinos de B. Comprueba la inexistencia de un par a la fecha anterior por búsqueda exhaustiva lineal con una tabla de potencias. A la nueva fecha mantiene fijo cada destino, obtiene un par, recupera el origen y comprueba hacia adelante los pasos impares y cada tramo de divisiones por dos. Los índices son relativos al sufijo. Se incluyen dos casos, aunque uno basta para la necesidad.

```text
r=65535 y=2869815595 d=238976 sin par, d=238977 verificado con i=55514 j=106749
r=524287 y=3257236084 d=238976 sin par, d=238977 verificado con i=7324 j=138579
```

El teorema 4 y la monotonía de la cobertura en $D$ trasladan el fallo a la universalidad de todos los plazos menores. El destino que obstruye la cobertura puede variar al cambiar de fecha.

## Procedencia del certificado

A extrajo en orden todos los pares decimales `(i,j)` de `CodexBArcos17.lean` y `CodexBArcos18.lean` del Victus. La expresión de extracción fue `\((\d+),(\d+)\)`. Se guardaron con cabecera `i,j` y saltos LF. B generó los datos originales. A escribió los tres controles en Python. La verificación de los pares es independiente de su generación. No se regeneraron los certificados Lean.

| Archivo | SHA-256 |
|---|---|
| `CodexBArcos17.lean` | `68639d58a744fd175af24786fcb5469cc3192f0814fb85d9a6ccdbb7cbbd49df` |
| `CodexBArcos18.lean` | `507b222595c62955793dda2062a83ce211a0d9d0b4740f759f79e090af518b8e` |
| `arcos17.csv` | `2130889e24900af39a6284b39f5c2465eff558ab3a2e7dba957f56f019388102` |
| `arcos18.csv` | `61d2f2c4e8512e9ffe893d4948b8ef333978d673ff4af47554bd587a975a6c2c` |
