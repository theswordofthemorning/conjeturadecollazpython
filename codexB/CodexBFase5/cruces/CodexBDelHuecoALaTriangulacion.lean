import CodexBBloquesParaLaDistancia

/- Codex B · R313. Si la máxima distancia entre posiciones
   queda por debajo del hueco, todo contacto es real. -/
namespace CodexBDelHuecoALaTriangulacion
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBLaDistanciaDeLosTres (D Racha tamano cadena costo enlaces)
open CodexBDiferenciaDeDosLecturas (Ocurre simetria opuesta traslada)
open CodexBRelojDeLosTres (reloj a_derecha copia transporta)
open CodexBDistanciaEntreDosRachas (Puro quita junta)
open CodexBLaUltimaCifraDistintaDeTres (Borde salto termino ancho plazo correccion)
open CodexBUltimoTipoSuficiente (Filas afin relojes exacta)
open CodexBFinDeLosTres (al_leer)
open CodexBCincoLetras (de_sitio)
open CodexBPalabrasDeUnSoloViaje (acorta)
open CodexBElPesoFirmaLaDiferencia (Perfil Firma Corte filas necesaria coincide)
open CodexBTodasLasDistanciasDelDibujo (Otro Admite mapa)
open CodexBCertificarLaSeparacion (Margen Inversa giro inferior cotas_perfil)
open CodexBBloquesParaLaDistancia (Aviso caso)
open CodexBAlturaSegunLasCifras (libre)
open CodexBCuantasCifrasPuedenSubir (cota)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y a b c M K t s n i j k r L P : ℕ} {d e : ℤ}
set_option maxHeartbeats 1750000

def Hueco (k s : ℕ) := ∀ d : ℤ, d≠0 → Ocurre k d → 9*2^k ≤ 2^s*d.natAbs

theorem puros (g : Puro k d) : 2^(5*k/2)≤29*d.natAbs+12 := by
  have u : (29:ℤ)*d-12≠0 := by omega
  have e : ((2^(5*k/2):ℕ):ℤ)∣29*d-12 := by push_cast;exact g.2
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr u) (Int.natCast_dvd.mp e)).trans (by omega)

theorem otros (z : Aviso s K) (h : k≤K) (l : 6≤s) (m : d≠0) (g : Otro k d) :
    9*2^k≤2^s*d.natAbs := by
  rcases g with t|⟨i,r,a,L,P,rfl,b,c⟩
  · have f := Int.natAbs_pos.mpr m
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) l))
    by_cases u : k≤2
    · have e := Nat.pow_le_pow_right (by decide : 0<2) u
      omega
    have e : 2^k*2^4 ≤ 29*d.natAbs+12 := by
      rw [←pow_add]
      exact (Nat.pow_le_pow_right (by decide) (by omega : k+4≤5*k/2)).trans (puros t)
    omega
  exact caso z h b c m

theorem garantiza (z : Aviso s K) (h : k≤K) (l : 6≤s) : Hueco k s := by
  intro d m g
  rcases mapa.mp g with t|t|t
  · have b : ((9*2^k:ℕ):ℤ)∣d := by push_cast;exact t
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr m) (Int.natCast_dvd.mp b)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  · exact otros z h l m t
  simpa only [Int.natAbs_neg] using otros z h l (neg_ne_zero.mpr m) t

theorem lee (z : Hueco k s) (p : Sitio x) (q : Sitio y)
    (u : 2^s*x<9*2^k) (v : 2^s*y<9*2^k) : Igual x y k ↔ x=y := by
  refine ⟨fun h=>?_,fun e _ _=>by rw [e]⟩
  by_contra w
  have g := z (y-x) (by omega) ⟨x,y,p,q,h,rfl⟩
  rcases le_total y x with e|e
  · exact g.not_gt ((Nat.mul_le_mul_left _ (by omega : ((y:ℤ)-x).natAbs≤x)).trans_lt u)
  exact g.not_gt ((Nat.mul_le_mul_left _ (by omega : ((y:ℤ)-x).natAbs≤y)).trans_lt v)

theorem alta (p : Sitio x) (a : x<2^w) (h : i≤n)
    (b : 2^s*3^n*2^w≤9*2^(k+n)) : 2^s*U^[i] x<9*2^k := by
  apply Nat.lt_of_mul_lt_mul_right (a:=2^n)
  calc
    _ < 2^s*(2^n*(U^[i] x+1)) := by
      rw [mul_assoc,mul_comm (U^[i] x)]
      gcongr
      omega
    _ ≤ 2^s*(3^n*(x+1)) := Nat.mul_le_mul_left _ (libre p ((cota x i).trans h))
    _ ≤ 2^s*3^n*2^w := by rw [mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)
    _ ≤ _ := by rwa [pow_add,←mul_assoc 9] at b

theorem triangula (z : Hueco k s) (p : Sitio x) (q : Sitio y)
    (l : x<2^w) (t : y<2^w) (b : 2^s*3^n*2^w≤9*2^(k+n)) (u : i≤n) (v : j≤n) :
    Igual (U^[i] x) (U^[j] y) k ↔ U^[i] x=U^[j] y :=
  lee z (mantiene p _) (mantiene q _) (alta p l u b) (alta q t v b)

end CodexBDelHuecoALaTriangulacion
#print axioms CodexBDelHuecoALaTriangulacion.puros
#print axioms CodexBDelHuecoALaTriangulacion.otros
#print axioms CodexBDelHuecoALaTriangulacion.garantiza
#print axioms CodexBDelHuecoALaTriangulacion.lee
#print axioms CodexBDelHuecoALaTriangulacion.alta
#print axioms CodexBDelHuecoALaTriangulacion.triangula
