import PerdicesMinimos
import Permanencia
import QuinceMenos

/-! Reutilización de las pruebas de forma afín de Ratón.
    Dos orígenes con sus coeficientes se comparan en el mismo sitio de T.
    Las hojas se leen en el mapa clásico y la conclusión en el atajo. -/
namespace PesoPadres
open Ocelotas PerdicesTamano Permanencia IgualdadIdentitaria

def Enlace (x : ℕ) (a : ℝ) (y : ℕ) (b : ℝ) : Prop :=
  ∃ i j, T^[i] x = T^[j] y ∧ a / inverso x i = b / inverso y j

variable {x y z : ℕ} {a b c : ℝ}

theorem Enlace.refl (x : ℕ) (a : ℝ) : Enlace x a x a := ⟨0,0,rfl,rfl⟩

theorem Enlace.symm (h : Enlace x a y b) : Enlace y b x a := by
  obtain ⟨i,j,e,f⟩ := h
  exact ⟨j,i,e.symm,f.symm⟩

theorem mover {i j : ℕ} (k : ℕ) (e : T^[i] x=T^[j] y)
    (f : a / inverso x i = b / inverso y j) :
    a / inverso x (i+k) = b / inverso y (j+k) := by
  rw [producto, producto, e, ← div_div, ← div_div, f]

theorem Enlace.trans (h : Enlace x a y b) (g : Enlace y b z c) : Enlace x a z c := by
  obtain ⟨i,j,e,f⟩ := h
  obtain ⟨k,l,u,v⟩ := g
  refine ⟨i+k,l+j,(avanzar e k).trans ?_,(mover k e f).trans ?_⟩
  · rw [add_comm j k]
    exact avanzar u j
  · rw [add_comm j k]
    exact mover j u v

theorem Enlace.gana (h : Enlace x a y b) (hb : 0<b)
    (hab : a<b ∨ a=b ∧ x<y) : Mejora x y := by
  obtain ⟨i,j,e,f⟩ := h
  have g := (div_eq_div_iff (inverso_pos x i).ne' (inverso_pos y j).ne').mp f
  refine ⟨i,j,e,?_⟩
  rcases hab with h|⟨rfl,h⟩
  · left
    apply lt_of_mul_lt_mul_left _ hb.le
    rw [← g]
    exact mul_lt_mul_of_pos_right h (inverso_pos y j)
  · right
    exact ⟨(mul_left_cancel₀ hb.ne' g).symm,h⟩

theorem par (e : x%2=0) : Enlace x a (x/2) (a/2) := by
  refine ⟨1,0,?_,?_⟩
  · simp [T,e]
  · simp [inverso,S,e]

theorem impar (e : x%2=1) : Enlace x a (3*x+1) (3*a) := by
  have d : (3*x+1)%2=0 := by omega
  refine ⟨1,1,?_,?_⟩
  · simp [T,e,d]
  · norm_num [inverso,S,e,d]
    ring

theorem paso_peso {f g : Forma} (h : pasoF f = some g) (t : ℕ) :
    Enlace (f.val t) f.a (g.val t) g.a := by
  have e := pasoF_bien h t
  have ha : f.a%2=0 := by
    by_contra h₀
    simp [pasoF,h₀] at h
  have hv : (f.val t)%2=f.b%2 := by
    simp [Forma.val, Nat.add_mod, Nat.mul_mod,ha]
  rw [← e]
  rcases Nat.mod_two_eq_zero_or_one f.b with hb|hb
  · have hc : (g.a:ℝ)=f.a/2 := by
      simp [pasoF,ha,hb] at h
      subst g
      symm
      apply (div_eq_iff (by norm_num : (2:ℝ)≠0)).mpr
      exact_mod_cast (show f.a=f.a/2*2 by omega)
    rw [hc, paso_par (hv.trans hb)]
    exact par (hv.trans hb)
  · have hc : (g.a:ℝ)=3*f.a := by
      simp [pasoF,ha,hb] at h
      subst g
      simp
    rw [hc,paso_impar (hv.trans hb)]
    exact impar (hv.trans hb)

theorem camino_peso {k : ℕ} {f g : Forma} (h : caminoF k f=some g) (t : ℕ) :
    Enlace (f.val t) f.a (g.val t) g.a := by
  induction k generalizing g with
  | zero =>
    simp [caminoF] at h
    subst g
    exact Enlace.refl _ _
  | succ k ih =>
    simp only [caminoF] at h
    split at h
    · rename_i z hz
      exact (ih hz).trans (paso_peso h t)
    · contradiction

theorem regla {M r pN pM : ℕ} {m : Forma} (hM : 0<M)
    (h : reglaBien M r pN pM m=true) (t : ℕ) : ¬ Permanente (M*t+r) := by
  intro hp
  obtain ⟨hm,hlt,_⟩ := reglaBien_bien h t
  unfold reglaBien at h
  split at h
  · rename_i g g' hg hg'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hgg, ha⟩, _⟩, _⟩ := h
    subst g'
    have e := (camino_peso hg' t).trans (camino_peso hg t).symm
    apply hp.2 _ hm
    apply e.gana (by exact_mod_cast hM)
    rcases ha.eq_or_lt with ha|ha
    · exact Or.inr ⟨by exact_mod_cast ha,hlt⟩
    · exact Or.inl (by exact_mod_cast ha)
  · contradiction

theorem hoja : ∀ (ar : Arbol) (M r : ℕ), 0<M → cubre M r ar=true →
    ∀ t, Permanente (M*t+r) → ∃ p ∈ abiertas M r ar, ∃ s, M*t+r=p.1*s+p.2
  | .abierta, M, r, _, _, t, _ => ⟨(M,r),by simp [abiertas],t,rfl⟩
  | .regla _ _ _, _, _, hM, h, t, hp => False.elim (regla hM h t hp)
  | .partir i d, M, r, hM, h, t, hp => by
    simp only [cubre,Bool.and_eq_true] at h
    have e : ∀ s, M*(2*s)=2*M*s := fun s => by rw [Nat.mul_left_comm,Nat.mul_assoc]
    obtain ⟨s, hs⟩ : ∃ s, t=2*s ∨ t=2*s+1 := ⟨t/2,by omega⟩
    rcases hs with rfl|rfl
    · rw [e] at hp ⊢
      obtain ⟨p,hp',a,he⟩ := hoja i (2*M) r (by omega) h.1 s hp
      exact ⟨p, List.mem_append.mpr (Or.inl hp'),a,he⟩
    · have e' : M*(2*s+1)+r=2*M*s+(r+M) := by
        rw [Nat.mul_add, Nat.mul_one, e]
        omega
      rw [e'] at hp ⊢
      obtain ⟨p,hp',a,he⟩ := hoja d (2*M) (r+M) (by omega) h.2 s hp
      exact ⟨p, List.mem_append.mpr (Or.inr hp'),a,he⟩

theorem raiz {r : ℕ} {ar : Arbol} (hc : cubre 36 r ar=true)
    (hm : (abiertas 36 r ar).all (fun q => q.1 == MF && decide (q.2 < MF)) = true)
    (hp : Permanente x) (hr : x%36=r) : x%MF ∈ (abiertas 36 r ar).map Prod.snd := by
  have hx : x=36*(x/36)+r := by omega
  obtain ⟨p,hp',s,hs⟩ := hoja ar 36 r (by decide) hc (x/36) (hx ▸ hp)
  have he := List.all_eq_true.mp hm p hp'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  refine List.mem_map.mpr ⟨p,hp',?_⟩
  rw [he.1,← hx] at hs
  unfold MF at *
  omega

#print axioms regla
#print axioms hoja
#print axioms raiz

theorem primera (h : Permanente x) : x%12=3 ∨ x%12=7 := by
  have hx := h.1
  by_contra e
  have alt : x%2=0 ∨ x%4=1 ∨ x%3=2 := by omega
  rcases alt with hp|hp|hp
  · apply fuga h
    exact ⟨1,by simp [S,hp]⟩
  · apply fuga h
    have hi : x%2=1 := by omega
    have hj : T x%2=0 := by have h₀ := T_impar hi; omega
    exact ⟨2,by norm_num [S,hi,hj]⟩
  · let m := (2*x-1)/3
    have him : m%2=1 := by unfold m; omega
    have hm : T m=x := by have h₀ := T_impar him; unfold m at *; omega
    apply h.2 m (by unfold m; omega)
    exact ⟨1,0,hm,Or.inl (by norm_num [inverso,S,him])⟩

theorem inicial (h : Permanente x) : x%MF ∈ listaAbiertas := by
  have h₁ := primera h
  have h₂ : x%36=3 ∨ x%36=7 ∨ x%36=15 ∨ x%36=19 ∨ x%36=27 ∨ x%36=31 := by omega
  simp only [listaAbiertas, List.mem_append]
  rcases h₂ with r|r|r|r|r|r
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (raiz cubre3 modulos3 h r)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (raiz cubre7 modulos7 h r)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (raiz cubre15 modulos15 h r))))
  · exact Or.inl (Or.inl (Or.inr (raiz cubre19 modulos19 h r)))
  · exact Or.inl (Or.inr (raiz cubre27 modulos27 h r))
  · exact Or.inr (raiz cubre31 modulos31 h r)

theorem pasoT {r : ℕ} (hx : x%2=r) (a : ℝ) : Enlace x a (T x) (a*3^r/2) := by
  refine ⟨1,0,rfl,?_⟩
  rw [show inverso (T x) 0=1 by simp [inverso,S], div_one]
  apply (div_eq_iff (inverso_pos _ _).ne').mpr
  simp only [inverso,S,hx,Nat.add_zero,pow_one]
  field_simp

theorem cimas_uno (u : ℕ) (a : ℝ) :
    Enlace u a (3*u+1) (3*a) ∨ Enlace (3*(3*u+1)+1) (9*a) (3*u+1) (3*a) := by
  rcases Nat.mod_two_eq_zero_or_one u with hu|hu
  · right
    rw [show 9*a=3*(3*a) by ring]
    exact (impar (by omega)).symm
  · exact Or.inl (impar hu)

theorem cimas_dos (u s q : ℕ) (a : ℝ) (eq : u+1=2^s*q) (hq : q%2=1) :
    Enlace u a (3*u+2) (3*a) ∨ Enlace (3*(3*u+2)+2) (9*a) (3*u+2) (3*a) := by
  induction s generalizing u q a with
  | zero =>
    simp only [pow_zero,one_mul] at eq
    have e : u%2=0 := by omega
    have f : (3*u+2)%2=0 := by omega
    have g : (3*(3*u+2)+2)%2=0 := by omega
    have hu := par (a:=a) e
    have hv := par (a:=3*a) f
    have hw := par (a:=9*a) g
    rw [show (3*u+2)/2=3*(u/2)+1 by omega, show 3*a/2=3*(a/2) by ring] at hv
    rw [show (3*(3*u+2)+2)/2=3*(3*(u/2)+1)+1 by omega, show 9*a/2=9*(a/2) by ring] at hw
    rcases cimas_uno (u/2) (a/2) with h|h
    · exact Or.inl (hu.trans (h.trans hv.symm))
    · exact Or.inr (hw.trans (h.trans hv.symm))
  | succ s ih =>
    rw [pow_succ',Nat.mul_assoc] at eq
    have e : u%2=1 := by omega
    have f : (3*u+2)%2=1 := by omega
    have g : (3*(3*u+2)+2)%2=1 := by omega
    have hu := pasoT e a
    have hv := pasoT f (3*a)
    have hw := pasoT g (9*a)
    have h₁ : T (3*u+2)=3*T u+2 := by have h₄ := T_impar f; have h₅ := T_impar e; omega
    have h₂ : T (3*(3*u+2)+2)=3*(3*T u+2)+2 := by have h₄ := T_impar g; have h₅ := T_impar e; omega
    rw [h₁, show 3*a*3^1/2=3*(a*3^1/2) by ring] at hv
    rw [h₂, show 9*a*3^1/2=9*(a*3^1/2) by ring] at hw
    have h₃ : T u+1=2^s*(3*q) := by
      rw [Nat.mul_left_comm]
      have h₆ := T_impar e
      omega
    rcases ih (T u) (3*q) (a*3^1/2) h₃ (by omega) with h|h
    · exact Or.inl (hu.trans (h.trans hv.symm))
    · exact Or.inr (hw.trans (h.trans hv.symm))

theorem conversion (k u : ℕ) :
    T^[k] u=Salidas.iterar k u ∧ S k u=Reinicios.peso k u := by
  induction k generalizing u with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply, S, Salidas.iterar, Reinicios.peso]
    exact ⟨(ih (T u)).1,congrArg (u%2+·) (ih (T u)).2⟩

theorem subida {k u w v : ℕ} (h : Salidas.iterar k u=v ∧ Reinicios.peso k u=w) (r t : ℕ) :
    Enlace (u+2^k*r*t) ((2:ℝ)^k*r) (v+3^w*r*t) ((3:ℝ)^w*r) := by
  have hi := Reinicios.alzar k u (r*t)
  rw [h.1,h.2] at hi
  rw [Nat.mul_assoc, Nat.mul_assoc (3^w)]
  refine ⟨k,0,?_,?_⟩
  · rw [(conversion k _).1,hi.1]
    rfl
  · simp only [inverso,(conversion k _).2,hi.2,S,pow_zero,div_one]
    field_simp

theorem quince {n l r : ℕ} {b : ℝ}
    (hl : 0<l) (hr : 0<r) (hb : b<65536)
    (hn : Enlace n 65536 (3*x+2) 177147)
    (e : Enlace l b x 59049) (f : Enlace r 16384 (3*(3*x+2)+2) 531441) :
    ¬ Permanente n := by
  obtain ⟨s,q,eq,hq⟩ := Cimas.quita (show x+1>0 by omega)
  have h := cimas_dos x s q 59049 eq hq
  norm_num at h
  intro p
  rcases h with h|h
  · exact p.2 _ hl ((e.trans (h.trans hn.symm)).gana (by norm_num) (Or.inl hb))
  · exact p.2 _ hr ((f.trans (h.trans hn.symm)).gana (by norm_num) (Or.inl (by norm_num)))

#print axioms inicial
#print axioms cimas_dos
#print axioms quince

theorem tres_extra {n : ℕ} (h : QuinceMenos.nueva n = true) : ¬Permanente n := by
  let t := n/65536
  have hn : n=n%65536+65536*t := (Nat.mod_add_div _ _).symm
  simp only [QuinceMenos.nueva,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (h|h)|h
  · rw [h] at hn
    rw [hn]
    apply quince (l:=35521+59049*t) (r:=9855+16384*t) (b:=59049) (x:=35521+59049*t)
        (by omega) (by omega) (by norm_num)
    · have a := subida (k:=16) (u:=39423) (w:=11) (v:=106565) (by decide +kernel) 1 t
      norm_num at a ⊢
      convert a using 1
      omega
    · have a := subida (k:=0) (u:=35521) (w:=0) (v:=35521) (by decide +kernel) 59049 t
      norm_num at a ⊢
      exact a
    · have a := subida (k:=14) (u:=9855) (w:=12) (v:=319697) (by decide +kernel) 1 t
      norm_num at a ⊢
      convert a using 1
      omega
  · rw [h] at hn
    rw [hn]
    apply quince (l:=27883+34992*t) (r:=13055+16384*t) (b:=34992) (x:=47054+59049*t)
        (by omega) (by omega) (by norm_num)
    · have a := subida (k:=16) (u:=52223) (w:=11) (v:=141164) (by decide +kernel) 1 t
      norm_num at a ⊢
      convert a using 1
      omega
    · have a := subida (k:=4) (u:=27883) (w:=3) (v:=47054) (by decide +kernel) 2187 t
      norm_num at a ⊢
      exact a
    · have a := subida (k:=14) (u:=13055) (w:=12) (v:=423494) (by decide +kernel) 1 t
      norm_num at a ⊢
      convert a using 1
      omega
  · rw [h] at hn
    rw [hn]
    apply quince (l:=35521+39366*t) (r:=14783+16384*t) (b:=39366) (x:=53282+59049*t)
        (by omega) (by omega) (by norm_num)
    · have a := subida (k:=16) (u:=59135) (w:=11) (v:=159848) (by decide +kernel) 1 t
      norm_num at a ⊢
      convert a using 1
      omega
    · have a := subida (k:=1) (u:=35521) (w:=1) (v:=53282) (by decide +kernel) 19683 t
      norm_num at a ⊢
      exact a
    · have a := subida (k:=14) (u:=14783) (w:=12) (v:=479546) (by decide +kernel) 1 t
      norm_num at a ⊢
      convert a using 1
      omega

theorem padre {n : ℕ} (h : Permanente n) : n%MF ∈ QuinceMenos.pendientes := by
  apply List.mem_filter.mpr
  refine ⟨inicial h, ?_⟩
  have e : QuinceMenos.nueva (n%MF)=QuinceMenos.nueva n := by
    unfold QuinceMenos.nueva
    rw [Nat.mod_mod_of_dvd n (by decide : 65536 ∣ MF)]
  rw [e]
  cases h₁ : QuinceMenos.nueva n with
  | false => rfl
  | true => exact False.elim (tres_extra h₁ h)

theorem uno_por_clase {v : ℕ} (hv : 0<v) :
    SinRepetir v ↔ ∃! n, Clase n v ∧ Permanente n ∧ n%MF ∈ QuinceMenos.pendientes := by
  constructor
  · intro hi
    obtain ⟨a,ha,hp⟩ := existe hv hi
    exact ⟨a,⟨ha,hp,padre hp⟩,fun b hb => unica hb.2.1 hp (hb.1.trans ha.symm)⟩
  · rintro ⟨a,⟨e,h,_⟩,_⟩
    exact e.sin_repetir (CasaRetrato.rasgo_inyectiva (fuga h))

theorem muro :
    CasaPlano.MuroB ↔ ∀ n, n%MF ∈ QuinceMenos.pendientes → ¬Permanente n := by
  rw [PerdicesMinimos.muroB_iff_sin_inyectivas]
  constructor
  · exact fun h n _ hp => h n hp.1 (CasaRetrato.rasgo_inyectiva (fuga hp))
  · intro h v hv hi
    obtain ⟨a,_,hp⟩ := existe hv hi
    exact h a (padre hp) hp

theorem dos_obligaciones :
    CasaPlano.Collatz ↔
    (∀ n, n%MF ∈ QuinceMenos.pendientes → ¬Permanente n) ∧
    ∀ x, ¬CasaPlano.Circuito x := by
  rw [PerdicesMinimos.collatz_iff_cruce_sin_circuitos,muro]

#print axioms tres_extra
#print axioms padre
#print axioms uno_por_clase
#print axioms muro
#print axioms dos_obligaciones

end PesoPadres
