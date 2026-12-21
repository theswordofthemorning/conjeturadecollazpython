"""Prueba el mapa y el lector de SQLite desde file://, sin red, en escritorio y móvil."""

import argparse
import json
from pathlib import Path
from playwright.sync_api import sync_playwright

# Nombre buscado -> pieza que debe quedar elegida (Focas es alias de Queltehues).
BUSQUEDAS = {'Perras': 'perras', 'Gatas': 'gatas', 'Jirafas': 'jirafas', 'Pumas': 'pumas', 'Ocelotas': 'ocelotas',
             'Perdices': 'perdices', 'Focas': 'queltehues', 'Corzas': 'corzas', 'Chinchillas': 'chinchillas',
             'Loras': 'loras', 'Ballenas': 'ballenas', 'Pingüinas': 'pinguinas', 'Flamencas': 'flamencas',
             'Vicuñas': 'vicunas', 'Luciérnagas': 'luciernagas',
             'El Zorro de 3 Collatz': 'zorro', 'Zorras': 'zorras', 'Fase 3': 'zorro',
             'Ratón': 'raton', 'Camaleonas': 'camaleonas', 'Tritonas': 'tritonas', 'Murciélagas': 'murcielagas',
             'Cobertura por visitas de menores': 'vicunas_cobertura', 'Primer representante de las clases': 'vicunas_altura'}


def verificar_base(pagina):
    pagina.locator('[data-vista="base"]').click()
    pagina.wait_for_selector('#db-datos tbody td')
    assert pagina.locator('#db-nombre').inner_text() == 'fase3variaciones'
    total = pagina.evaluate('D.tablas.fase3variaciones.total')
    assert pagina.locator('#db-cuenta').inner_text() == f'{total} de {total} filas'
    pagina.locator('#db-serie').select_option('tres_cimas')
    pagina.locator('#db-campo').select_option('plazo')
    pagina.locator('#db-buscar').fill('9')
    pagina.locator('#db-suma input').check()
    pagina.locator('#db-huecos input').check()
    assert pagina.locator('#db-datos tbody tr').first.locator('td').all_inner_texts() == [
        'tres_cimas', '2026-12-13', '23', '9', '9', '8', '4', '6', '3', '9', '8', '9', '3', '1']
    pagina.locator('#db-limpiar').click()
    pagina.locator('#db-serie').select_option('abc_escala_cinco')
    pagina.locator('#db-campo').select_option('plazo')
    pagina.locator('#db-buscar').fill('195')
    assert pagina.locator('#db-datos tbody tr').count() == 2
    assert pagina.locator('#db-datos tbody tr').last.locator('td').all_inner_texts() == [
        'abc_escala_cinco', '2026-12-14', '256', '195', '256', '7841782021137826515',
        '7841782021122946619', '7841782021135456595', '7841782021122946619',
        '175', '175', '175', '12509976', '2369920']
    pagina.locator('#db-limpiar').click()
    pagina.locator('#db-despues').click()
    assert pagina.locator('#db-pagina').input_value() == '2'
    objetos = pagina.evaluate('Object.keys(D.tablas)')
    assert pagina.locator('#db-pestanas [role=tab]').count() == len(objetos)
    for nombre in objetos:
        # Al materializar fase3clases en móvil se han medido más de 10 s.
        pagina.locator('#tab-' + nombre).click()
        pagina.wait_for_function("""n => document.querySelector('#db-nombre').textContent === n &&
            !document.querySelector('#db-panel').inert""", arg=nombre, timeout=30000)
        assert pagina.locator('#db-datos th').count() == pagina.evaluate('n => D.tablas[n].columnas.length', nombre)
        assert pagina.evaluate('document.documentElement.scrollWidth <= window.innerWidth + 1'), nombre
        if nombre == 'fase3abcd':
            cabecera = pagina.locator('#db-datos th button[data-col="9"]')
            cabecera.click()
            cabecera.click()
            assert pagina.locator('#db-datos tbody tr').first.locator('td').nth(9).inner_text() == '7841782021137826515'
            pagina.locator('#db-campo').select_option('D')
            pagina.locator('#db-buscar').fill('784178202113545659')
            total = pagina.evaluate('D.tablas.fase3abcd.total')
            assert pagina.locator('#db-cuenta').inner_text() == f'0 de {total} filas'
        if nombre == 'fase3conteos':
            cabecera = pagina.locator('#db-datos th button').filter(has_text='total')
            cabecera.click()
            cabecera.click()
            assert pagina.locator('#db-datos tbody tr').first.locator('td').nth(4).inner_text() == '3520718463172499551'
            pagina.locator('#db-serie').select_option('enlaces_posteriores')
            pagina.locator('#db-campo').select_option('indice')
            pagina.locator('#db-buscar').fill('30')
            assert pagina.locator('#db-datos tbody tr').count() == 1
            assert pagina.locator('#db-datos tbody tr td').all_inner_texts() == [
                'enlaces_posteriores', '2026-12-15', '30', '25', '44665360',
                '4990742', '10090254', '4990742', '5099512', '34575106']
        if nombre == 'fase3clases':
            pagina.locator('#db-serie').select_option('tres_cimas')
            pagina.locator('#db-campo').select_option('resto')
            pagina.locator('#db-buscar').fill('324')
            assert pagina.locator('#db-datos tbody tr').first.locator('td').nth(4).inner_text() == '324'
    return len(objetos)


def verificar_fase4(pagina):
    def abrir(ancla, nombre):
        pagina.locator(f'#db-atajos a[href="#{ancla}"]').click()
        pagina.wait_for_function("""n => document.querySelector('#db-nombre').textContent === n &&
            !document.querySelector('#db-panel').inert""", arg=nombre, timeout=10000)
        total = pagina.evaluate('n => D.tablas[n].total', nombre)
        assert pagina.locator('#db-cuenta').inner_text() == f'{total} de {total} filas'
        assert pagina.evaluate('document.documentElement.scrollWidth <= window.innerWidth + 1')
        return total

    total = abrir('fase4', 'fase4tandas')
    assert total >= 20
    for campo, filtro in [('nivel', '5'), ('marcha', '1'), ('salida', 'estructural')]:
        pagina.locator('#db-' + campo).select_option(filtro)
    pagina.locator('#db-campo').select_option('clave')
    pagina.locator('#db-buscar').fill('fase4_entre_mapas')
    assert pagina.locator('#db-cuenta').inner_text() == f'1 de {total} filas'
    assert pagina.locator('#db-datos tbody td').first.inner_text() == 'F4-08'
    pagina.locator('#db-limpiar').click()
    assert pagina.locator('#db-cuenta').inner_text() == f'{total} de {total} filas'
    assert abrir('metodos', 'fase4metodos') >= 1
    assert pagina.locator('#db-marcha').is_hidden()
    pagina.locator('#db-nivel').select_option('0')
    assert pagina.locator('#db-datos tbody a[href$="clasesfusion.py"]').count() > 0
    assert abrir('balance', 'fase4balance') == 6
    pagina.locator('#db-salida').select_option('estructural')
    assert pagina.locator('#db-datos tbody tr').count() == 2
    assert sorted(pagina.locator('#db-datos tbody tr td:last-child').all_inner_texts()) == ['4', '9']
    return total


def verificar(navegador_local=None):
    resultados = []
    with sync_playwright() as motor:
        navegador = motor.chromium.launch(headless=True, executable_path=navegador_local)
        for ancho, alto in ((1440, 1000), (390, 844)):
            contexto = navegador.new_context(viewport={'width': ancho, 'height': alto}, offline=True)
            pagina = contexto.new_page()
            errores = []
            solicitudes = []
            pagina.on('pageerror', lambda error: errores.append(str(error)))
            pagina.on('request', lambda peticion: solicitudes.append(peticion.url))
            ruta = Path(__file__).with_name('MapaDependenciasComplex.html')
            pagina.goto(ruta.as_uri())
            assert pagina.evaluate("cy.nodes('.pieza').length") == pagina.evaluate("D.piezas.length")
            assert pagina.evaluate("cy.edges().length === flechas.length")
            assert pagina.evaluate("""flechas.every(f => !['usa','registrada'].includes(f.tipo) ||
                cy.getElementById(f.desde).position().y > cy.getElementById(f.hasta).position().y)""")
            for nombre, pieza in BUSQUEDAS.items():
                pagina.locator('#buscar').fill(nombre)
                pagina.locator('#buscar').press('Enter')
                assert pagina.evaluate('fijado') == pieza, nombre
                assert pagina.evaluate(f"cy.getElementById('{pieza}').hasClass('elegido')"), nombre
                titulo = pagina.evaluate(f"piezas.get('{pieza}').titulo")
                assert titulo in pagina.locator('#panel h2').inner_text(), nombre
            # Al elegir una pieza se encienden sus apoyos y se apaga el resto.
            pagina.evaluate("elegir('hienas')")
            assert pagina.evaluate("cy.getElementById('gao_densidad').hasClass('tenue')") is False
            assert pagina.evaluate("cy.edges('.apoyo').length") >= 1
            assert pagina.evaluate("cy.nodes('.tenue').length") > 50
            pagina.locator('#ver-todo').click()
            assert pagina.evaluate("cy.nodes('.tenue').length") == 0
            pagina.locator('#ir-actual').click()
            assert pagina.evaluate("fijado === D.actual")
            assert pagina.evaluate("piezas.get(D.actual).titulo") in pagina.locator('#panel h2').inner_text()
            pagina.evaluate("elegir('zorro')")
            for ficha in ('zorro_salidas', 'zorro_cimas', 'zorro_reinicios',
                          'zorro_pendientes', 'zorro_intercambios',
                          'zorro_orden', 'zorro_precision', 'zorro_vigentes', 'zorro_ruptura', 'zorro_hojas',
                          'zorro_tres_marcas', 'zorro_descenso_marcas', 'zorro_empates',
                          'zorro_potencias', 'zorro_cruce_inverso', 'zorro_peso_potencias',
                          'zorro_prefijo_peso', 'zorro_orden_directo', 'zorro_tabla_fase3', 'zorro_cinco_pasos', 'zorro_plazos_fusion', 'zorro_primeras_visitas', 'zorro_escala_prefijo', 'zorro_elevaciones', 'zorro_adelanto_quinto', 'zorro_adelanto_cuatro', 'zorro_tamano_visitante', 'zorro_rotacion_visita', 'zorro_calendario_uno', 'zorro_reloj_cuatro', 'zorro_cupo_resto', 'zorro_fechas_juntas', 'zorro_intermedias', 'zorro_patron_uno', 'zorro_sitios_uno', 'zorro_retorno_estrecho', 'zorro_frecuencia_cuatro', 'zorro_orden_cuatro', 'zorro_parejas_locales', 'zorro_margen_cortes', 'zorro_enlace_cortes', 'zorro_ventanas_interiores', 'zorro_itinerarios', 'zorro_fase_constante', 'zorro_continuaciones',
                          'zorro_cajas', 'zorro_empalmes', 'zorro_permutaciones', 'zorro_colas', 'zorro_coste',
                          'zorro_siete', 'zorro_altura_vecinas', 'zorro_ternas', 'zorro_tasa_siete',
                          'zorro_franjas', 'zorro_final_vecinas', 'zorro_margen', 'zorro_un_paso',
                          'zorro_terminal', 'zorro_salida_universal', 'zorro_treinta_calendarios',
                          'zorro_cierre_fechas', 'zorro_una_clase', 'zorro_enlaces_posteriores',
                          'zorro_cociente_vivas'):
                pagina.locator(f'#panel [data-ir="{ficha}"]').first.click()
                assert pagina.evaluate('fijado') == ficha
                pagina.locator('#panel [data-ir="zorro"]').first.click()
                assert pagina.evaluate('fijado') == 'zorro'
            pagina.evaluate("elegir('zorro_cierre_fechas')")
            for apoyo in ('zorro_pendientes', 'zorro_corte29', 'zorro_meseta_universal'):
                assert pagina.evaluate("id => ancestros(fijado).has(id)", apoyo), apoyo
            assert not pagina.evaluate("ancestros(fijado).has('zorro_treinta_calendarios')")
            pagina.evaluate("elegir('raton')")
            for frente in ('camaleonas', 'tritonas', 'murcielagas'):
                pagina.locator(f'#panel [data-ir="{frente}"]').first.click()
                assert pagina.evaluate('fijado') == frente
                assert pagina.locator(f'#panel a[href$="{frente.upper()}.md"]').count()
                pagina.locator('#panel [data-ir="raton"]').first.click()
                assert pagina.evaluate('fijado') == 'raton'
            pagina.evaluate("elegir('vicunas')")
            pagina.locator('#panel [data-ir="vicunas_altura"]').first.click()
            assert pagina.evaluate("fijado === 'vicunas_altura'")
            assert pagina.evaluate("ancestros(fijado).has('schlickewei') && ancestros(fijado).has('rhin')")
            assert not pagina.evaluate("descendientes(fijado).has('vicunas')")
            assert pagina.locator('#panel details a[href$="UMBRAL_DE_LA_RAMPA.md"]').count()
            pagina.locator('#ver-todo').click()
            pagina.locator('[data-vista="nombres"]').click()
            assert pagina.locator('#inventario tbody tr').count() == pagina.evaluate("D.inventario.length")
            assert pagina.evaluate('document.documentElement.scrollWidth <= window.innerWidth + 1'), 'Nombres desbordan'
            pagina.locator('#buscar').fill('Lurrus')
            assert pagina.locator('#inventario tbody tr').count() == 1
            pagina.locator('#buscar').fill('')
            pagina.locator('[data-vista="alarmas"]').click()
            assert pagina.locator('#vista-alarmas .tarjeta').count() >= 5
            pagina.locator('[data-vista="afirmaciones"]').click()
            assert pagina.locator('#lista-afirmaciones .af').count() == pagina.evaluate("D.afirmaciones.length")
            assert pagina.evaluate('document.documentElement.scrollWidth <= window.innerWidth + 1'), 'Afirmaciones desbordan'
            pagina.locator('#estado-af').select_option('refutado')
            assert pagina.locator('#lista-afirmaciones .af').count() == pagina.evaluate("D.conteo.refutado")
            pagina.locator('[data-vista="correcciones"]').click()
            assert pagina.locator('#lista-correcciones .af').count() == pagina.evaluate("D.correcciones.length")
            pagina.locator('[data-vista="arbol"]').click()
            cantidad = verificar_base(pagina)
            tandas = verificar_fase4(pagina)
            pagina.locator('[data-vista="arbol"]').click()
            assert not errores, errores
            assert not [url for url in solicitudes if url.startswith(('http:', 'https:'))], solicitudes
            assert pagina.evaluate('document.documentElement.scrollWidth <= window.innerWidth + 1')
            resultados.append({'version': pagina.evaluate('D.version'), 'huella_base': pagina.evaluate('D.huella_base'),
                               'modo': 'Complex', 'pestañas': cantidad, 'ancho': ancho, 'alto': alto, 'errores': errores,
                               'busquedas': len(BUSQUEDAS), 'frente': pagina.evaluate('D.actual'),
                               'inventario': pagina.evaluate('D.inventario.length'), 'tandas_fase4': tandas})
            contexto.close()
        navegador.close()
    return resultados


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--salida', type=Path, required=True)
    parser.add_argument('--navegador', help='Ejecutable Chromium o Chrome local')
    argumentos = parser.parse_args()
    resultado = verificar(argumentos.navegador)
    argumentos.salida.write_text(json.dumps(resultado, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print('OK. Mapa y tablas sin conexión en escritorio y móvil.')
