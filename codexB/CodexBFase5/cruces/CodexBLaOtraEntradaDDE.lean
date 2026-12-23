import CodexBTestigoDeUnaSubida

/- Codex B · R243. Si aparece DDE, la primera D tiene un
   compañero de la misma clase de sitios a menos de la mitad.
   La fórmula se verifica con cuatro y tres pasos de T. -/
namespace CodexBLaOtraEntradaDDE
open Salidas (iterar T)
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee)
open CodexBOchoFilas (U)
open CodexBRetornoDeLetras (sitio)
open CodexBSeisArranques (sube)
open CodexBPalabrasDeCincoLetras (mantiene)
open CodexBSaldoDeLosPrefijos (Desde letra)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm)
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y : ℕ}
set_option maxHeartbeats 1500000

def DDE (x : ℕ) := lee x=.D ∧ lee (U x)=.D ∧ lee (U (U x))=.E
def Primero (x : ℕ) := Sitio x ∧ ∀ y, Sitio y → Identicos x y → x≤y

theorem dos_entradas (t : ℕ) :
    iterar 4 (16*t+3)=9*t+2 ∧ iterar 3 (8*t+1)=9*t+2 := by
  have a : T (16*t+3)=24*t+5 := by rw [T];split <;> omega
  have b : T (24*t+5)=36*t+8 := by rw [T];split <;> omega
  have c : T (36*t+8)=18*t+4 := by rw [T];split <;> omega
  have d : T (18*t+4)=9*t+2 := by rw [T];split <;> omega
  have r : T (8*t+1)=12*t+2 := by rw [T];split <;> omega
  have v : T (12*t+2)=6*t+1 := by rw [T];split <;> omega
  have w : T (6*t+1)=9*t+2 := by rw [T];split <;> omega
  rw [iterar,a,iterar,b,iterar,c,iterar,d,iterar,iterar,r,iterar,v,iterar,w,iterar]
  exact ⟨rfl,rfl⟩

theorem forma (p : Sitio y) (h : DDE y) : y%9=8 ∧ y%16=3 := by
  obtain ⟨u,v,w⟩ := h
  have q := sitio p
  have a := sube p (.inr u) v
  have b : 2*U (U y)=3*U y+1 := by
    rcases CodexBCuatroPasosDeUve.local_ q with e|e|e|e
    · exact e.2.2
    · have B := e.2.1
      simp [CodexBCuatroPasosDeUve.Dos,CodexBCuatroPasosDeUve.Baja,w] at B
    · have B := e.1
      simp [CodexBCuatroPasosDeUve.Baja,v] at B
    · simp [v] at e
  have t := CodexBCincoLetras.de_sitio p
  rw [u] at t
  change 8=y%9 at t
  have e : U (U y)%4=0 := by
    unfold lee at w
    split_ifs at w
    omega
  omega

theorem pareja (p : Sitio y) (h : DDE y) :
    Sitio (y/2) ∧ Identicos y (y/2) ∧ 2*(y/2)+1=y := by
  obtain ⟨a,b⟩ := forma p h
  refine ⟨.inr (by omega),(CodexBIdentidad.shortcut ..).mpr ?_,by omega⟩
  have t := dos_entradas (y/16)
  rw [show 16*(y/16)+3=y by omega,show 8*(y/16)+1=y/2 by omega] at t
  exact ⟨4,3,t.1.trans t.2.symm⟩

theorem doble (p : Primero x) (q : Sitio y) (g : Identicos x y) (h : DDE y) :
    2*x<y := by
  obtain ⟨s,v,k⟩ := pareja q h
  have u := p.2 _ s (identicos_trans g v)
  omega

theorem de_clase (p : Primero x) (h : ¬Identicos x 1) : Desde x :=
  ⟨p.1,h,fun i=>p.2 _ (mantiene p.1 i) (CodexBCincoPosiciones.mismo _ _)⟩

theorem existe (p : 0<x) : ∃ y, Primero y ∧ Identicos x y := by
  classical
  have t : ∃ y, Sitio y ∧ Identicos x y := ⟨_,CodexBMismoViajeEnCincoLetras.entra p⟩
  obtain ⟨q,e⟩ := Nat.find_spec t
  exact ⟨_,⟨q,fun y s u=>Nat.find_min' t ⟨s,identicos_trans e u⟩⟩,e⟩

end CodexBLaOtraEntradaDDE
#print axioms CodexBLaOtraEntradaDDE.dos_entradas
#print axioms CodexBLaOtraEntradaDDE.forma
#print axioms CodexBLaOtraEntradaDDE.pareja
#print axioms CodexBLaOtraEntradaDDE.doble
#print axioms CodexBLaOtraEntradaDDE.de_clase
#print axioms CodexBLaOtraEntradaDDE.existe

