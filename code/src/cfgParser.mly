%{
%}

%token ALT
%token IS
%token RULEEND
%token EOF
%token <string> NONTERMINAL
%token <string> TERMINAL

%start <Cfg.t> rule_list

%%

rule_list:
  EOF { [] }
  | xs=rule ys=rule_list { xs @ ys }
;

rule:
    l=NONTERMINAL IS rs=separated_nonempty_list(ALT, list(element)) RULEEND
      { List.map (fun r -> (l, r)) rs }
;

element:
    n=NONTERMINAL { n }
  | t=TERMINAL { t }
;

%%
