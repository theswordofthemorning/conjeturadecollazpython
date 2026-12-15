/- Uso de las máscaras sólo por debajo de k=9. Una transición
   disminuye k en una unidad como máximo. -/
import TablaDosLotes
namespace RamaImpar
set_option maxHeartbeats 2500000

structure ZonaDos (r k C : Nat) : Prop where
  minK : 1≤k
  pos : 1≤C
  bajo : 1≤r → 2^k<C
  alto : 3*C<10*2^k
  bit : admiteDos r k C=true

theorem origenCorrecto {b d C : Nat} (l : d=1 ∨ d=2) (h : 3*C+1=9*2^(b+1)+2^b*d) :
    admiteDos 1 (b+1) C=true := by
  by_cases hb : 8≤b
  · simp [admiteDos,show 9≤b+1 by omega]
  have q := List.all_eq_true.mp entradasDos b (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true] at q
  have u : origenDos b d=true := by rcases l with rfl|rfl; exact q.1; exact q.2
  unfold origenDos at u
  dsimp only at u
  rw [←h, Nat.add_sub_cancel,Bool.or_eq_true,bne_iff_ne] at u
  rw [show C=3*C/3 by omega]
  exact u.resolve_left (by omega)

theorem mueveCorrecto {r k C t b F : Nat} (z : ZonaDos r k C)
    (a : t≤1) (l : t≤r)
    (p : 2^b*(2*C+1)+3*(1-t)*2^(k+b-t)=3*F+(1+4*t*2^(k+b-t))) :
    1≤k+b-t ∧ admiteDos (1-t) (k+b-t) F=true := by
  by_cases h : 9≤k+b-t
  · exact ⟨by omega,by simp [admiteDos,h]⟩
  have h1 := z.minK
  have g := List.all_eq_true.mp filasDos (k-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel h1,Bool.and_eq_true] at g
  have f : filaDos k t=true := by
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
    · exact g.1
    · exact g.2
  have b1 : admiteDos 1 k C=true ∨ (t=0 ∧ admiteDos 0 k C=true) := by
    by_cases q : r=0
    · exact Or.inr ⟨by omega,q ▸ z.bit⟩
    · left
      have m := z.bit
      unfold admiteDos bitDos at m ⊢
      rwa [show min r 1=min 1 1 by omega] at m
  unfold filaDos at f
  have g1 := z.alto
  have q := List.all_eq_true.mp f C (List.mem_range.mpr (by omega))
  rw [if_pos (And.intro z.pos (And.intro z.alto (And.intro
    (fun t1 : t=1 => z.bajo (by omega)) b1)))] at q
  have v := List.all_eq_true.mp q b (List.mem_range.mpr (by omega))
  unfold mueveDos at v
  dsimp only at v
  rw [p,Nat.add_sub_cancel,Bool.or_eq_true,bne_iff_ne] at v
  have w := v.resolve_left (by omega)
  rw [show 3*F/3=F by omega] at w
  refine ⟨?_,w⟩
  by_cases e : k+b-t=0
  · rw [e] at w
    simp [admiteDos,bitDos,mascaraDos] at w
  · omega

theorem anclasDos {r k C j n m : Nat} (z : ZonaDos r k C)
    (l : 4*C<13*2^k) (h : 11≤Reinicios.peso 16 n)
    (x : Salidas.iterar j m+(2*C+1)=2^k*(Salidas.iterar 16 n+7))
    (b : j+k≤Reinicios.peso j m+6) (v : 2^j*(2^k*3^11)≤3^(Reinicios.peso j m)*2^16) :
    k=1 ∧ C=6 := by
  have p := z.minK
  have t : k≤6 := by have := cantidad j m; omega
  have u := List.all_eq_true.mp basesDos (k-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel p] at u
  unfold baseDos at u
  have f := List.all_eq_true.mp u C (List.mem_range.mpr (by omega))
  have g := z.bit
  unfold admiteDos at g
  rw [Bool.or_eq_true,decide_eq_true_eq] at g
  have h1 := g.resolve_left (by omega)
  have q : bitDos 0 k C=true ∨ bitDos 1 k C=true := by
    by_cases w : r=0
    · exact Or.inl (w ▸ h1)
    · right
      unfold bitDos at h1 ⊢
      rwa [show min r 1=min 1 1 by omega] at h1
  rw [if_pos (And.intro l q),Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at f
  exact f.resolve_right (fun a =>
    leeRamas (t:=Salidas.iterar 16 n) (by simp) x (by omega) v h (by decide) a)

#print axioms origenCorrecto
#print axioms mueveCorrecto
#print axioms anclasDos
end RamaImpar
