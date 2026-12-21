# Codex B · Los 6354 cruzan ya con doce tritos de t

[Ensayo de Astra en 23, F4-323 a 325](../../depuracion/fase4_20261218/INICIO_INTERIOR.md)
· [La capa de 49 y los cinco de peso 16](../CodexBIntermedia/CodexBIntermedia.md)

**Cotas de cobertura por recuento exacto externo**. Raíz → 6800
padres \(x=r+589824t\) → subfamilias de 373 bits y \(0\le b\le14\)
tritos de t. Con T que divide los pares por dos y lleva los impares a
\((3x+1)/2\), también tras 1, una casilla cerrada garantiza a cada
miembro un positivo menor de órbita común a dos relojes libres.

## Resultado

En el cruce con doce tritos externos quedan 446 padres pendientes.
[Los dos que faltaban](CodexBCruces.csv) también mejoran en trece.
En catorce ya estaban bajo el umbral de cien abiertas por mil millones.

Padre | En doce con la lectura inicial de 15 | Con la lectura prolongada
---:|---:|---:
288303 | 100,097885207248 | 99,946050297911
336039 | 100,135931749539 | 99,987926235533

Los números son partes por mil millones redondeadas al más próximo.
[Resumen por nivel](CodexBMedidas.csv) · [contraste](CodexBContraste.txt).
Los porcentajes siguientes se redondean hacia abajo.

Tritos de t | Peor padre, primero si empatan | Piso del peor | Piso medio | Superan 99,99999 %
---:|---:|---:|---:|---:
0 | 65535 | 99,999952843272 % | 99,999995714401 % | 6340
12 | 262143 | 99,999955596111 % | 99,999996212390 % | 6354
14 | 262143 | 99,999955700036 % | 99,999996222635 % | 6354

Los [21 pendientes con menos de 120 por mil millones](CodexBCercanos.csv)
a catorce tritos se concentran en las cabeceras 6471, 8359, 18203,
26159, 44903, 45307 y 47195. El más cercano es 476955, con
114,559786004113. Esta tabla clasifica la cota alcanzada por el
procedimiento. No afirma que esos 21 sean los únicos mejorables.

## Lectura y alcance del control

Los 6795 padres de peso inicial menor que 16 se examinan en 23,
a siete bits de t. Desde la fecha 16 se usa \(k=\min(15,w)\)
tritos internos hasta la saturación de [las cuatro pruebas](../CodexBPrecision/CodexBPrecision.md#2-qué-cambia-y-hasta-dónde-llega-la-prueba-en-lean).
No hay vuelta a diez al pasar por 34. Se emplean los avisos de 16 y
el tratamiento de los pequeños de F4-240. En los descuentos binarios
adicionales sólo se emplean cilindros de retirada hasta 49 inclusive.
Omitir un descuento posterior deja una cota válida. Se mantienen los
cinco padres de peso 16 del cruce por signo anterior. Respecto de ese
punto de partida mejoran **las 101925 entradas restantes**.

Los dos cálculos de 23 a 49 comparten la capa de entrada en 49.
[Uno](CodexBRecuperar.cpp) usa el residuo físico de \(T^j x\), palabras
inversas y contadores de 32 bits por bloque. El otro convierte toda
la capa a \(2^j T^jx\), comprueba la repetición de las elevaciones y
suma en bloques de 64 bits. Las 283438 consultas coinciden. La
comprobación anterior desde 389 por dos vías había comparado todos los
saldos de 36 de peso inicial 16. Aquí se comprueba la misma frontera
por su huella y se usa en los dos cálculos. No se atribuye independencia
a los datos compartidos.

La [adaptación de los controles](CodexBAdaptar.py) utiliza la
[lectura de precisión plena](CodexBCifras.py). El repaso físico valida
97344 prefijos y cinco descuentos parciales. Se vuelven a usar las 72652
firmas de F4-307 dando peso cero a los prefijos que ya no se necesitan.
La [segunda suma](CodexBSegunda.py) agrupa antes de aplicar las columnas,
y la [comparación](CodexBContrastar.py) recorre las 102000 entradas.
Estos cálculos son externos a Lean.

## Repetición en el HP

El [script](CodexBRepetirPlena.sh) parte de los directorios locales
de la [precisión de 15](../CodexBQuince/CodexBQuince.md) y de la
[capa de 49](../CodexBIntermedia/CodexBIntermedia.md#3-verificación).
Como sexto argumento se puede indicar el directorio J23 ya generado para
contrastar de nuevo desde las respuestas de las consultas.
[Huellas](CodexBHuellas.txt).

```bash
b="$lab/codexB/CodexBPlena"
bash "$b/CodexBRepetirPlena.sh" "$lab" "$w/vecino" "$w/todos" "$w/intermedia" "$w/plena"
```
