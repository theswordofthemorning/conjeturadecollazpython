/- La invariancia por el factor 3 basta para todos los positivos. -/
import LeyPositiva

namespace DosRaices
open Salidas Copa TresUnos SaltoTrece

def Triple := ∀ n, 0<n → Junta n (3*n)

theorem siete_doce {n : Nat} (hn : n%12=7) :
    Junta n (9*((2*n+1)/3)) := by
  refine ⟨2,3,?_⟩
  rw [iterar,paso ((3*n+1)/2) (by omega),
      iterar,paso ((9*n+5)/4) (by omega),iterar]
  rw [iterar,paso (9*n+5) (by omega),iterar,paso ((9*n+5)/2) (by omega),
      iterar,paso ((9*n+5)/4) (by omega)]
  rfl

theorem menor (h : Triple) (n : Nat) (hn : 1<n) :
    ∃ m, 0<m ∧ m<n ∧ Junta n m := by
  by_cases he : n%2=0
  · refine ⟨n/2,by omega,by omega,1,0,?_⟩
    simp [iterar,T,he]
  by_cases hd : n%3=0
  · refine ⟨n/3,by omega,by omega,?_⟩
    have hr := h (n/3) (by omega)
    rw [show 3*(n/3)=n by omega] at hr
    exact vuelta hr
  by_cases hv : n%3=2
  · refine ⟨(2*n-1)/3,by omega,by omega,0,1,?_⟩
    rw [iterar,iterar,paso n (by omega)]
    rfl
  by_cases hp : n%4=1
  · refine ⟨(3*n+1)/4,by omega,by omega,2,0,?_⟩
    rw [iterar,iterar,paso ((3*n+1)/2) (by omega),iterar,paso ((3*n+1)/4) (by omega)]
    rfl
  let m := (2*n+1)/3
  have hm : 0<m := by unfold m; omega
  have hu := trans (h m hm) (h (3*m) (by omega))
  rw [show 3*(3*m)=9*m by omega] at hu
  exact ⟨m,hm,by unfold m; omega, trans (siete_doce (by omega)) (vuelta hu)⟩

theorem escala : CotaRama.Ley ↔ Triple := by
  constructor
  · exact fun h n hn => CotaRama.comun (h n hn) (h _ (by omega))
  intro h n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases he : n=1
    · exact ⟨0,he⟩
    obtain ⟨m,hm,hl,hg⟩ := menor h n (by omega)
    exact (mismo_fin hg).mpr (ih m hl hm)

theorem vinculo {a : Nat} (h : Ley a) (i : Nat) (hi : i=0 ∨ a≤i+1)
    (u : Nat) (hu : u%3≠0) : Junta (3^i*u) u := by
  rcases hi with he|hv
  · rw [he,Nat.pow_zero,Nat.one_mul]; exact ⟨0,0,rfl⟩
  exact quitar h hv hu

theorem dos_unidades : CotaRama.Ley ↔ Ley 2 := by
  constructor
  · exact fun h => subir (unidad.mp h)
  intro h
  apply escala.mpr
  intro n hn
  obtain ⟨i,u,hi,hu⟩ := factor n hn
  rw [hi,←Nat.mul_assoc,←Nat.pow_succ']
  exact trans (vinculo h i (by omega) u hu) (vuelta (quitar h (by omega) hu))

#print axioms siete_doce
#print axioms escala
#print axioms dos_unidades
end DosRaices
