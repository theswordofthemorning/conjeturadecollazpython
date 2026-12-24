import CodexBPerfilesPorFilas

/- Codex B · R310. Clasificación completa de las diferencias con
   signo, sin cota de altura para los dos sitios. -/
namespace CodexBTodasLasDistanciasDelDibujo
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
open CodexBPerfilesPorFilas (directo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y a n i j k r L P : ℕ} {d e : ℤ}
set_option maxHeartbeats 2250000

def Otro (k : ℕ) (d : ℤ) := Puro k d ∨
  ∃ i r a L P, k = i+(r+1) ∧ Perfil i a L P ∧ Firma L P a r d

def Admite (k : ℕ) (d : ℤ) := ((9:ℤ)*2^k∣d) ∨ Otro k d ∨ Otro k (-d)

theorem orienta (p : Sitio x) (q : Sitio y) (h : Corte x y i a r) :
    Otro (i+(r+1)) ((y:ℤ)-x) := by
  refine .inr ⟨i,r,a,_,_,rfl,⟨h.2.1.2.2.1,x,p,h.2.1.1,rfl,rfl⟩,(necesaria p q h).1⟩

theorem final (h : Igual x y (i+(r+1))) (a : cifra (U^[i] x)≠3)
    (t : Racha (U (U^[i] x)) r)
    (e : U^[i+(r+1)] x%9 ≠ U^[i+(r+1)] y%9)
    (p : Sitio x) (q : Sitio y) : Admite (i+(r+1)) ((y:ℤ)-x) := by
  have mueve (z m : ℕ) : U^[m+(i+1)] z=U^[m] (U (U^[i] z)) := by
    rw [Function.iterate_add_apply,Function.iterate_succ_apply']
  have g : Racha (U (U^[i] y)) r := by
    intro j l
    have b := h (j+(i+1)) (by omega)
    rw [mueve,mueve] at b
    exact b.symm.trans (t j l)
  rw [show i+(r+1)=r+(i+1) by omega,mueve,mueve] at e
  have u := sitio (mantiene p i)
  have v := sitio (mantiene q i)
  have b := mt (transporta u v t g).mpr e
  have c : cifra (U^[i] x)<3 := by have := CodexBCuatroCifrasYElExtremo.cota (U^[i] x);omega
  have f := h i (by omega)
  have k := acorta h (by omega : i ≤ i+(r+1))
  unfold Sitio at u v
  by_cases w : U (U^[i] x)%9=2
  · exact .inr (.inl (orienta p q ⟨k,⟨rfl,f.symm,c,w,by omega⟩,t,g⟩))
  refine .inr (.inr ?_)
  rw [neg_sub]
  exact orienta q p ⟨simetria k,⟨f.symm,rfl,c,by omega,by omega⟩,g,t⟩

theorem necesaria_total (p : Sitio x) (q : Sitio y) (h : Igual x y k) :
    Admite k ((y:ℤ)-x) := by
  classical
  by_cases e : U^[k] x%9=U^[k] y%9
  · have z := Nat.modEq_iff_dvd.mp ((codigo p q).mpr ⟨h,e⟩)
    push_cast at z
    exact .inl (dvd_trans (mul_dvd_mul_left (9:ℤ) (pow_dvd_pow 2 (cotas x k).1)) z)
  by_cases z : Racha x k
  · have b : Racha y k := fun j l=>(h j l).symm.trans (z j l)
    have g := mt (transporta p q z b).mpr e
    have v := p
    have w := q
    unfold Sitio at v w
    by_cases l : x%9=2
    · exact .inr (.inl (.inl (CodexBDistanciaEntreDosRachas.restos p q z b l (by omega))))
    refine .inr (.inr (.inl ?_))
    rw [neg_sub]
    exact CodexBDistanciaEntreDosRachas.restos q p b z (by omega) (by omega)
  unfold Racha at z
  push Not at z
  obtain ⟨m,u,w⟩ := z
  let F := fun j=>cifra (U^[j] x)≠3
  let i := Nat.findGreatest F (k-1)
  have l : i<k := (Nat.findGreatest_le (P:=F) (k-1)).trans_lt (by omega)
  have t : F i := Nat.findGreatest_spec (P:=F) (by omega : m≤k-1) w
  obtain ⟨r,f⟩ : ∃ r, k = i+(r+1) := ⟨k-i-1,by omega⟩
  have b : Racha (U (U^[i] x)) r := by
    intro j g
    have a : ¬F (j+(i+1)) :=
      Nat.findGreatest_is_greatest (P:=F) (by change i<_;omega) (by omega : j+(i+1)≤k-1)
    have c : cifra (U^[j+(i+1)] x)=3 := not_not.mp a
    rwa [Function.iterate_add_apply,Function.iterate_succ_apply'] at c
  rw [f] at h e ⊢
  exact final h t b e p q

theorem posible (g : Otro k d) : Ocurre k d := by
  rcases g with h|⟨i,r,a,L,P,rfl,p,h⟩
  · exact CodexBDistanciaEntreDosRachas.realiza h
  exact CodexBElPerfilRealizaLaDiferencia.realiza p h

theorem mapa : Ocurre k d ↔ Admite k d := by
  constructor
  · rintro ⟨x,y,p,q,h,rfl⟩
    exact necesaria_total p q h
  rintro (g|g|g)
  · exact directo g
  · exact posible g
  simpa using opuesta (posible g)

end CodexBTodasLasDistanciasDelDibujo
#print axioms CodexBTodasLasDistanciasDelDibujo.orienta
#print axioms CodexBTodasLasDistanciasDelDibujo.final
#print axioms CodexBTodasLasDistanciasDelDibujo.necesaria_total
#print axioms CodexBTodasLasDistanciasDelDibujo.posible
#print axioms CodexBTodasLasDistanciasDelDibujo.mapa
