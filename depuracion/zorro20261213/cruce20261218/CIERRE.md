# Verificación del cruce con Banthia · 19 de diciembre de 2026

**Se completó la unión de los certificados externos y las pruebas de
Ratón.** El aviso de espera en la [cuenta](CUENTA.md) queda como
antecedente. Las hipótesis aritméticas de cada enunciado siguen vigentes.

## Qué quedó probado

* En la banda de impares \(N/3<n<N\), sea \(A(N)\) el número que
  llega a 1 tanto en el mapa clásico en a lo sumo
  \(\lfloor10{,}42818\ln n\rfloor\) pasos como en el de impar a
  impar en a lo sumo \(\lfloor3{,}47606\ln n\rfloor\) pasos.
  [`Ratón.Flexible.todos`](lean/CuentaCompleta.lean) da
  \(A(N)\ge\lfloor N/2^{405924}\rfloor\) para todo \(N\) natural.
  Desde 512 también vale \(N\le2^{405924}A(N)\). El exponente
  anterior era 414806. El factor de mejora en el denominador es
  \(2^{8882}\).
* [`Ratón.banda_padre`](lean/CierreInverso.lean) traslada la
  [garantía](DIRECTA.md) a los índices de cada padre con el coste de
  su prefijo. Se preservan ambos plazos.
* [`Ratón.masa_minimo`](lean/CierreInverso.lean) da para el mínimo
  positivo \(m\) de **cualquier** clase de reunión una densidad al menos
  \(3/(2^{423509}\lfloor(3m+1)/2\rfloor)\). También la obtiene para la
  carga del residuo de ese mínimo. El [árbol de destino variable](TRONCO.md)
  aporta los dos certificados de `Datos`.
* La [prueba finita de retiro](RETIRO_FINITO.md) exige todavía una
  cota superior para las respuestas adversas. La [separación de ciclos
  y fugas](DESFASE.md) sigue dejando abiertas ambas masas.

La cifra de más de 99,9 % de [visitas](VISITAS.md) usa un intervalo
de destino. La de [Ratón](SUBFAMILIAS.md) usa una reunión con un menor.
Ninguna acredita ese porcentaje de llegadas a 1. Siguen 6800 padres.

## Evidencia local

Lean 4.35.0-rc2, Linux x86_64. Revisión externa
`13d5a77337e26bec24e11c0b70c441deddf3a15c`. Los
[3020 fuentes](banthia/fuentes.sha256) de la unión de las dos
importaciones se cotejaron con Git y se compilaron por tandas.
El control volvió a ejecutar ambas raíces. Se completaron los
430 módulos locales con la opción de [reanudación](CONTROL.md).
El generador de palabras de Victus 2 utiliza un destino temporal
nuevo incluso al reanudar y se verifica su huella antes de instalarlo.

[Informe de axiomas](evidencia/axiomas.txt) con 43 consultas externas y
1918 locales. En 38 no se declara ningún axioma. Las restantes sólo usan
subconjuntos de `propext`, `Classical.choice` y `Quot.sound`.
No aparece `sorryAx`. SHA-256 del informe, incluida la cabecera de versión,
`b2c2ab02da5eb50e9dbc7ffa93a2a3aff1c0d6ee9f685c7659379e13b35d9d0c`.

Se leyeron 24108 filas de términos. Coincidieron byte por byte los
[25 resultados](evidencia/dependencias.csv), el [desglose por
módulos](evidencia/modulos.csv), las [36 series de
mínimos](evidencia/minimos.csv) y los [25 pagos](evidencia/eval_pagos.csv).
El informe sólo cubre las declaraciones consultadas. Los recuentos
externos que las fichas identifican como tales conservan ese alcance.

## Pausa de la segunda pasada local

El 19 de diciembre, a petición de Omar, se interrumpió la repetición
desde un directorio nuevo. Se comprobaron las huellas del fuente, del
objeto y del registro de los primeros **139 de 430** módulos locales,
hasta `Trits11991`. El 140, `TiemposIguales`, quedó sin marca final.
El informe de 1961 consultas citado arriba corresponde a la primera
pasada completa.

Para continuar esa repetición, conservar `independiente`, `lib`
y `doble/compiled` del mismo respaldo. El [control](CONTROL.md)
admite `REANUDAR=1` y vuelve a comprobar las dependencias de cada
objeto. El relevo local está en `collatzAuxiliar/relevo-20261219-0107`.

## Segunda pasada local completada

El 19 de diciembre de 2026 se reanudó el control en Linux a partir de
una copia recuperada del relevo. Se verificaron las huellas de los
cuatro archivos del respaldo. El verificador revisó de nuevo las 139
marcas y completó los 291 módulos que faltaban, de `TiemposIguales`
a `LeerPruebas`. Se cotejó la lista de 3020 fuentes externas y se
usaron los objetos externos de la primera compilación. El control volvió
a ejecutar las dos raíces. La repetición independiente cubre la parte
local.

El [cotejo de las dos pasadas](evidencia/dosPasadas.txt) comprueba las
430 marcas en cada salida y la identidad de claves y fuentes entre ambas.
Son idénticos byte a byte los cinco informes, el listado de fuentes
externas y las 24108 filas de términos. Las 1961 consultas conservan los
axiomas indicados arriba. El cotejo puede repetirse con las dos salidas
locales del [control formal](CONTROL.md), desde esta carpeta.

```sh
python3 -B -I control/cotejoPasadas.py --primera "$PRIMERA" --segunda "$SEGUNDA"
```
