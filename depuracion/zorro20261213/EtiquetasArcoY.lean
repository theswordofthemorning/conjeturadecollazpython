/- Hasta la fecha del regreso de un arco sólo se añade la hoja inicial
   a las del destino. -/
import InicioArcoY
namespace EtiquetasArcoY
open GiroY TerminalesHuella FechasTerminales VecinasPrefijo EtiquetasRegreso
open FuenteTerminal RelojFuente HojasFuente Salidas IndiceTerminal

variable {n m a e c t v s H d x : Nat}

theorem separar (g : Hojas (H+1) x t) : Hoja x t ∨ Hojas H (T x) t := by
  obtain ⟨i,k,u⟩ := g
  cases i with
  | zero => exact Or.inl u
  | succ i =>
    rw [show i+1=1+i by omega,sumar] at u
    exact Or.inr ⟨i,by omega,u⟩

theorem cero (q : Fuente (3*m) s) (p : Entrada x (3*m) 0) (w : c≤1)
    (u0 : iterar (3+c) x=81*m+20) (g : Hojas (3+c) x t) :
    t=s ∨ Hoja (81*m+20) t := by
  have h : Hoja x t → t=s ∨ Hoja (81*m+20) t := by
    intro u
    rcases (HojasFuente.union q p).mp u with z|z
    · exact Or.inl z
    have r := FechasTerminales.impar (by omega : (18*(3*m)+13)%2=1)
    rw [show T (18*(3*m)+13)=81*m+20 by unfold T;split <;> omega] at r
    exact Or.inr (FechasTerminales.paso r z)
  rcases final p with rfl|rfl
  · have z : iterar 1 (24*(3*m)+17) = 108*m+26 := by
      change T _=_
      unfold T;split <;> omega
    have u : iterar 2 (24*(3*m)+17) = 54*m+13 := by
      rw [show 2=1+1 from rfl,sumar,z]
      change T _=_
      unfold T;split <;> omega
    have b : iterar 3 (24*(3*m)+17) = 81*m+20 := by
      rw [show 3=2+1 from rfl,sumar,u]
      change T _=_
      unfold T;split <;> omega
    have z0 : c=0 := by
      by_cases o : c=0
      · exact o
      rw [show 3+c=3+1 by omega,sumar 3 1,b] at u0
      change T _=_ at u0
      unfold T at u0
      split at u0 <;> omega
    subst c
    have y := g
    rcases (une _ _ 2).mp y with y|y
    · have j := FechasTerminales.quitar (H:=1) (par (by omega) (by omega)) y
      have k := FechasTerminales.quitar (H:=0) (unoCuatro (by change (24*(3*m)+17)%4=1;omega)) j
      obtain ⟨i,r,w⟩ := k
      rw [show i=0 by omega] at w
      exact h w
    have w : T (iterar 2 (24*(3*m)+17))=81*m+20 := by
      rw [u];unfold T;split <;> omega
    rw [w] at y
    exact Or.inr y
  let a := 2*(24*(3*m)+17)+1
  have z : iterar 1 a = 216*m+53 := by
    change T _=_
    unfold T a;split <;> omega
  have u : iterar 2 a = 324*m+80 := by
    rw [show 2=1+1 from rfl,sumar,z]
    change T _=_
    unfold T;split <;> omega
  have b : iterar 3 a = 162*m+40 := by
    rw [show 3=2+1 from rfl,sumar,u]
    change T _=_
    unfold T;split <;> omega
  have g : Hojas 4 a t := by
    obtain ⟨i,v,r⟩ := g
    exact ⟨i,by omega,r⟩
  have y := FechasTerminales.quitar (H:=3) (par (by omega) (by omega)) g
  have j := FechasTerminales.quitar (H:=2) (par (by omega) (by omega)) y
  have k := FechasTerminales.quitar (H:=1) (unoCuatro (by omega)) j
  rcases (une _ _ 0).mp k with v|v
  · obtain ⟨i,r,w⟩ := v
    rw [show i=0 by omega] at w
    exact h w
  change Hoja (T a) t at v
  rw [show a=16*(9*m+2)+3 by unfold a;omega,tercera,
      show T (6*(9*m+2)+1)=81*m+20 by unfold T;split <;> omega] at v
  rcases v with r|r
  · rw [show 16*(9*m+2)+3=2*(24*(3*m)+17)+1 by omega] at r
    exact h r
  exact Or.inr r

theorem antes (q : Fuente (3*m) s) (p : Entrada x (3*m) d) (w : c≤1)
    (u0 : iterar (d+3+c) x=81*m+20) (g : Hojas (d+3+c) x t) :
    t=s ∨ Hoja (81*m+20) t := by
  induction d generalizing x with
  | zero => exact cero q p w u0 g
  | succ d ih =>
    rw [show d+1+3+c=d+3+c+1 by omega] at g
    rw [show d+1+3+c=1+(d+3+c) by omega,sumar 1] at u0
    rcases separar g with r|r
    · exact Or.inl (primera q p r)
    exact ih (avanzar p) u0 r

theorem regreso (g : Giro e c n m) (p : Fuente (3*m) s) :
    Hojas (e+6+c) (81*n+20) t ↔ t=s ∨ Hoja (81*m+20) t := by
  have z : iterar (e+6+c) (81*n+20) = 81*m+20 := by
    have u := (GiroY.fecha g).2.1
    rw [show 9*(9*n+2)+2=81*n+20 by omega] at u
    omega
  constructor
  · obtain ⟨a,r,y,f⟩ := InicioArcoY.preparar g
    have k : iterar 2 (81*n+20)=a := by
      change T (T _)=_
      unfold T
      split <;> split <;> omega
    rw [show e+6+c=2+(e+1+3+c) by omega,sumar 2,k] at z
    intro h
    rw [show e+6+c=2+(e+1+3+c) by omega,cola,k] at h
    rcases h with q|q
    · have o : ¬Nueva (iterar 1 (81*n+20)) := by
        change ¬Nueva (T _)
        apply par <;> unfold T <;> split <;> omega
      have u := quitar o q
      have v : ¬Nueva (iterar 0 (81*n+20)) := by
        change ¬Nueva (81*n+20)
        exact par (by omega) (by omega)
      obtain ⟨i,j,l⟩ := quitar v u
      rw [show i=0 by omega] at l
      exact Or.inl ((InicioArcoY.inicial g p).mp l)
    exact antes p f g.1 z q
  rintro (h|h)
  · exact ⟨0,Nat.zero_le _,(InicioArcoY.inicial g p).mpr h⟩
  exact ⟨_,Nat.le_refl _,by rwa [z]⟩

theorem despues (g : Giro e c n m) (p : Fuente (3*m) s) (r : e+6+c≤H) :
    Hojas H (81*n+20) t ↔ t=s ∨ Hojas (H-(e+6+c)) (81*m+20) t := by
  have z : iterar (e+6+c) (81*n+20) = 81*m+20 := by
    have u := (GiroY.fecha g).2.1
    rw [show 9*(9*n+2)+2=81*n+20 by omega] at u
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le r
  rw [cola _ _ (e+6+c),z,regreso g p,Nat.add_sub_cancel_left]
  exact ⟨fun h => h.elim (fun y => y.imp_right (fun x => ⟨0,Nat.zero_le _,x⟩)) Or.inr,
    fun h => h.imp_left Or.inl⟩

end EtiquetasArcoY
#print axioms EtiquetasArcoY.antes
#print axioms EtiquetasArcoY.regreso
#print axioms EtiquetasArcoY.despues
