/- En las fechas cero, uno y dos, una hoja suficientemente alta sólo
   admite diez fórmulas. No hace falta que toda fórmula se realice. -/
import AislamientoCero
namespace HojasAltasDos
open Salidas VecinasPrefijo TerminalesHuella FechasTerminales AislamientoCero

def Forma (H x t : Nat) :=
  3*t+1=2*x ∨ 4*t=3*x+1 ∨
  (1≤H ∧ (8*t=9*x+5 ∨ 32*t=27*x+23)) ∨
  (2≤H ∧ (16*t=27*x+19 ∨ 64*t=81*x+73 ∨ 256*t=243*x+283 ∨
    1024*t=729*x+1105 ∨ 32*t=27*x+11 ∨ 32*t=27*x+3))

variable {a b c p x t H : Nat}

theorem corta (h : Hoja a t) : a=t ∨ ∃ b, Baja a b ∧ Hoja b t := by
  obtain ⟨⟨n,w⟩,z⟩ := h
  cases w with
  | fin => exact Or.inl rfl
  | paso u v => exact Or.inr ⟨_,u,⟨_,v⟩,z⟩

theorem cota (g : 0<a) (h : Hoja a t) : a=t ∨ 4*t≤3*a+1 := by
  rcases corta h with u|⟨b,r,v⟩
  · exact Or.inl u
  have := RelojFuente.limite (VecinasPrefijo.menor g r).1 v.1
  have := cuarta r
  omega

theorem regla (h : Baja a b) :
    2*b=a ∨ 4*b=3*a+1 ∨ (a%3=2 ∧ 3*b+1=2*a) ∨ 2*b+1=a := by
  unfold Baja at h
  omega

theorem residuo (h : Hoja a t) : t%3≠2 :=
  fun y => h.2 ((2*t-1)/3) (Or.inr (Or.inr (Or.inl ⟨y,by omega⟩)))

theorem cero (o : x%9=2) (e : x≤81*p+20) (g : 54*p+13≤t)
    (h : Hoja x t) : Forma H x t := by
  have := unicoPaso o e g h
  unfold Forma
  omega

theorem uno (o : x%9=2) (e : x≤81*p+20) (g : 54*p+13≤t)
    (j : 1≤H) (h : Hoja (T x) t) : Forma H x t := by
  by_cases u : Hoja x t
  · exact cero o e g u
  have r := ocho (by omega) (show Nueva x from ⟨t,h,u⟩)
  have v : 2*T x=3*x+1 := by unfold T; split <;> omega
  obtain ⟨b,w,y⟩ := abrir (impar (by omega : x%2=1)) h
  have k : b≠x := by rintro rfl; exact u y
  have l := regla w
  have f := residuo h
  have i : 4*b=3*T x+1 ∨ 2*b+1=T x := by omega
  have m := RelojFuente.limite (VecinasPrefijo.menor (by omega) w).1 y.1
  have ii : 8*b=9*x+5 := by
    clear r o l
    rcases i with a|a
    · omega
    have s := cota (VecinasPrefijo.menor (by omega) w).1 y
    have z : b=t := by omega
    have : t%3=2 := by omega
    exact False.elim (f this)
  clear r o l u h k v i w
  refine Or.inr (Or.inr (Or.inl ⟨j,?_⟩))
  rcases corta y with q|⟨c,d,z⟩
  · exact Or.inl (by omega)
  have s := regla d
  have a := cuarta d
  have n := cota (VecinasPrefijo.menor (by omega) d).1 z
  have : c=t := by omega
  have : b%3=1 := by omega
  exact Or.inr (by omega)

theorem dosCortas (g : 13≤t) (v : b<2*t) (f : b%3=1) (h : Hoja b t) :
    t=b ∨ 4*t=3*b+1 ∨ 16*t=9*b+7 := by
  rcases corta h with y|⟨c,d,q⟩
  · exact Or.inl y.symm
  have l := regla d
  have m := RelojFuente.limite (VecinasPrefijo.menor (by omega) d).1 q.1
  have r : 4*c=3*b+1 := by omega
  clear l f h d
  rcases corta q with y|⟨a,w,z⟩
  · exact Or.inr (Or.inl (by omega))
  have j := regla w
  have y := cuarta w
  have k := cota (VecinasPrefijo.menor (by omega) w).1 z
  have eq : a=t := by omega
  have o : c%3=1 := by omega
  exact Or.inr (Or.inr (by omega))

theorem dosD (e : x≤81*p+20) (g : 54*p+13≤t) (v : 64*b=81*x+73)
    (h : Hoja b t) :
    64*t=81*x+73 ∨ 256*t=243*x+283 ∨ 1024*t=729*x+1105 := by
  have f : b%3=1 := by omega
  have z : b<2*t := by omega
  rcases dosCortas (by omega) z f h with q|q|q
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by clear f; omega))
  exact Or.inr (Or.inr (by clear f; omega))

set_option maxHeartbeats 700000 in
theorem dos (o : x%9=2) (e : x≤81*p+20) (g : 54*p+13≤t)
    (j : 2≤H) (h : Hoja (T (T x)) t) : Forma H x t := by
  by_cases u : Hoja (T x) t
  · exact uno o e g (by omega) u
  have r := ocho (show 0<T x by unfold T; split <;> omega) (show Nueva (T x) from ⟨t,h,u⟩)
  have v : 2*T (T x)=3*T x+1 := by
    generalize T x=b at *
    unfold T
    split <;> omega
  obtain ⟨b,w,y⟩ := abrir (impar (by omega : T x%2=1)) h
  have k : b≠T x := by rintro rfl; exact u y
  have m := RelojFuente.limite (VecinasPrefijo.menor (by omega) w).1 y.1
  have z := cuarta w
  have d : 2*T x=3*x+1 := by
    by_cases p : x%2=0
    · have : T x=x/2 := by unfold T; split <;> omega
      omega
    unfold T
    split <;> omega
  have l := regla w
  have f := residuo h
  have i : 16*b=27*x+19 ∨ 8*b=9*x+1 := by omega
  clear w z k r v d l m u h o
  refine Or.inr (Or.inr (Or.inr ⟨j,?_⟩))
  rcases corta y with q|⟨c,baja,a⟩
  · exact Or.inl (by omega)
  have s := regla baja
  have le := cuarta baja
  have bnd := cota (VecinasPrefijo.menor (by omega) baja).1 a
  rcases i with i|i
  · have b3 : b%3=1 := by omega
    by_cases o : 4*c=3*b+1
    · have := dosD e g (by omega : 64*c=81*x+73) a
      exact Or.inr (by omega)
    have o2 : 2*c≤b := by omega
    have eq : c=t := by omega
    have q : 2*c+1=b := by clear i le bnd; omega
    clear s f bnd le b3
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  have eq : c=t := by omega
  have q : 4*c=3*b+1 := by clear le bnd; rcases s with c1|c1|c1|c1 <;> omega
  clear s f bnd le
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))

theorem formas (o : x%9=2) (e : x≤81*p+20) (g : 54*p+13≤t)
    (j : H≤2) (h : Hojas H x t) : Forma H x t := by
  obtain ⟨i,m,r⟩ := h
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact cero o e g r
  · exact uno o e g m r
  exact dos o e g m r

end HojasAltasDos
#print axioms HojasAltasDos.cero
#print axioms HojasAltasDos.uno
#print axioms HojasAltasDos.dos
#print axioms HojasAltasDos.formas
