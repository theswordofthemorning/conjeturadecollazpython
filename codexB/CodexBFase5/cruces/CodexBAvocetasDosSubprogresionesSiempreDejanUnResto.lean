import CodexBAvocetasQuitarDeUnaIdentidadElPasoCoprimoConTres
import CodexBAvocetasCuatroMilSetecientosQuinceNodosParaElPrimerCorte

/- Codex B · R2138 · Avocetas. Si no hay identidad en ninguna cola,
todo paso admisible consume un trito. Dos progresiones dejan siempre
una clase entera descubierta, aunque se permitan pasos diferentes. -/
namespace CodexBAvocetasDosSubprogresionesSiempreDejanUnResto
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (Unica modulo)
open CodexBAvocetasQuitarDeUnaIdentidadElPasoCoprimoConTres (Subregla quita)
open CodexBAvocetasCuatroMilSetecientosQuinceNodosParaElPrimerCorte (X ninguna)
variable {x J U a b u v : ℕ}

theorem trito (p : 0<a) (h : ¬Unica x J U) (f : Subregla x J U a) :
    3 ∣ a := by
  by_contra z
  exact h (quita p (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3) |>.mpr z) f)

theorem fuera (p : 3 ∣ a) (q : 3 ∣ b) (u v : ℕ) :
    ∃r<3,∀t i j : ℕ,r+3*t≠u+a*i ∧ r+3*t≠v+b*j := by
  have e : ∃r<3,r%3≠u%3 ∧ r%3≠v%3 := by
    by_cases h : u%3≠0 ∧ v%3≠0
    · exact ⟨0,by decide,by omega⟩
    by_cases l : u%3≠1 ∧ v%3≠1
    · exact ⟨1,by decide,by omega⟩
    exact ⟨2,by decide,by omega⟩
  obtain ⟨r,l,h,g⟩ := e
  obtain ⟨a',rfl⟩ := p
  obtain ⟨b',rfl⟩ := q
  refine ⟨r,l,fun t i j=>⟨fun s=>h ?_,fun s=>g ?_⟩⟩
  · have d := congrArg (·%3) s
    rwa [mul_assoc,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at d
  · have d := congrArg (·%3) s
    rwa [mul_assoc,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at d

theorem dos (p : 0<a) (q : 0<b)
    (f : Subregla (X u) 23 11 a) (g : Subregla (X v) 23 11 b) :
    ∃r<3,∀t i j : ℕ,r+3*t≠u+a*i ∧ r+3*t≠v+b*j :=
  fuera (trito p (ninguna u) f) (trito q (ninguna v) g) u v

end CodexBAvocetasDosSubprogresionesSiempreDejanUnResto
#print axioms CodexBAvocetasDosSubprogresionesSiempreDejanUnResto.trito
#print axioms CodexBAvocetasDosSubprogresionesSiempreDejanUnResto.fuera
#print axioms CodexBAvocetasDosSubprogresionesSiempreDejanUnResto.dos
